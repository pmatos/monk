#!/usr/bin/env bash
# Runs the differential harness over tests/koan/
# (pmatos/funk#13, docs/decisions/testing-and-harness.md#the-harness-program):
# the one command for the whole corpus. The pre-commit hook koan-harness
# calls it, locally and in CI. It builds koan-ref (build-spec.sh --lean) and
# monk (build-monk.sh), has monk_ir's generator print its modules through
# examples/koan_texts.mojo, and runs
# scripts/harness/main.py, which checks that monk verify and koan-ref validate
# give every text the same verdict, and runs every test of the corpus on
# koan-ref and as native code. Then scripts/harness/check_invalid.py runs the
# harness on each fixture corpus of scripts/harness/fixtures/ and checks that
# it reports the fixture's test invalid: pmatos/funk#18's frozen divisor
# (docs/decisions/testing-and-harness.md#the-invalid-verdict-is-itself-tested),
# and a recursion deeper than native code's stack
# (docs/decisions/testing-and-harness.md#a-run-that-outgrows-its-stack).
# Last, scripts/harness/testfloat.py checks koan-ref's float arithmetic and
# comparisons against Berkeley TestFloat's vectors, which it builds at
# pinned commits
# (docs/decisions/testing-and-harness-float-references.md#the-testfloat-check).
set -euo pipefail

if [[ $# -ne 0 ]]; then
    echo "Usage: $0" >&2
    exit 2
fi

repo_root=$(git -C "$(dirname "${BASH_SOURCE[0]}")/.." rev-parse --show-toplevel)
cd "$repo_root"

# koan-ref, monk and native code run code from this repository; keep CI
# tokens away.
unset GH_TOKEN GITHUB_TOKEN

# Before the Lean build, so that a missing Python fails at once.
if ! python3 -c 'import sys; sys.exit(sys.version_info < (3, 11))'; then
    echo "The harness needs Python 3.11 or later, for tomllib." >&2
    exit 1
fi

# The only way to run Lake here: under the guards of ADR-2026-10-29-2135.
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
monk=$tmp/monk

scripts/build-spec.sh --lean
scripts/build-monk.sh "$monk"
scripts/build-monk.sh --example koan_world_build "$tmp/koan_world_build"
scripts/build-monk.sh --example koan_texts "$tmp/koan_texts"
"$tmp/koan_texts" "$tmp/generated"

status=0
harness=(python3 scripts/harness/main.py --monk "$monk"
    --koan-ref "$repo_root/lean/.lake/build/bin/koan-ref"
    --world-builder "$tmp/koan_world_build"
    --generated "$tmp/generated" tests/koan)
if [[ -z "${GITHUB_STEP_SUMMARY:-}" ]]; then
    "${harness[@]}" || status=$?
else
    "${harness[@]}" | tee "$tmp/harness.out" || status=$?
fi
invalid=0
python3 scripts/harness/check_invalid.py --monk "$monk" \
    --koan-ref "$repo_root/lean/.lake/build/bin/koan-ref" || invalid=$?
moves=0
python3 scripts/harness/check_volatile_moves.py --monk "$monk" \
    --koan-ref "$repo_root/lean/.lake/build/bin/koan-ref" \
    --world-builder "$tmp/koan_world_build" || moves=$?
testfloat=0
python3 scripts/harness/testfloat.py \
    --koan-ref "$repo_root/lean/.lake/build/bin/koan-ref" |
    tee "$tmp/testfloat.out" || testfloat=$?
# In CI, the counts also go to the job summary (ADR-2026-11-05-1408).
if [[ -n "${GITHUB_STEP_SUMMARY:-}" ]] &&
    ! python3 -I scripts/suite_summary.py harness "$tmp/harness.out" "$status" "$invalid"; then
    status=$((status ? status : 1))
fi
if [[ -n "${GITHUB_STEP_SUMMARY:-}" ]]; then
    read -ra totals < <(tail -n 1 "$tmp/testfloat.out")
    if ! python3 -I scripts/suite_summary.py counts \
        "Berkeley TestFloat's vectors on koan-ref" "${totals[@]}"; then
        testfloat=$((testfloat ? testfloat : 1))
    fi
fi
if [[ $status -eq 0 ]]; then
    status=$invalid
fi
if [[ $status -eq 0 ]]; then
    status=$moves
fi
if [[ $status -eq 0 ]]; then
    status=$testfloat
fi
exit "$status"
