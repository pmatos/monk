#!/usr/bin/env bash
# Runs one Mojo check over monk: format, build or test. The pre-commit hooks
# mojo-format, mojo-build and mojo-test call it, locally and in CI.
# pyproject.toml pins the Mojo nightly, and uv installs it on first use.
#
# format FILE...  formats each FILE in place; pre-commit fails the hook when
#                 a file changes
# build           precompiles each package in src/, and builds the entry
#                 point src/main.mojo and each program of examples/ through
#                 build-monk.sh, with warnings as errors
# test            runs every tests/mojo/test_*.mojo, MOJO_TEST_JOBS (4) at a
#                 time, with warnings as errors. With MOJO_TEST_SHARD=I/N it
#                 runs only shard I of N: the files whose place in the sorted
#                 list, counted from 0, is I-1 modulo N. CI runs the N shards
#                 as parallel jobs (docs/decisions/process-ci.md)
set -euo pipefail

usage() {
    echo "Usage: $0 format FILE... | build | test" >&2
    exit 2
}

[[ $# -ge 1 ]] || usage
cd "$(git -C "$(dirname "${BASH_SOURCE[0]}")/.." rev-parse --show-toplevel)"

mojo=(uv run --locked --group mojo mojo)

case "$1" in
    format)
        shift
        [[ $# -gt 0 ]] || exit 0
        exec "${mojo[@]}" format --quiet "$@"
        ;;
    build)
        [[ $# -eq 1 ]] || usage
        tmp=$(mktemp -d)
        trap 'rm -rf "$tmp"' EXIT
        for pkg in src/*/; do
            pkg=${pkg%/}
            echo "== $pkg"
            "${mojo[@]}" precompile --Werror -I src -o "$tmp/$(basename "$pkg").mojoc" "$pkg"
        done
        # A package may not hold main(), so the entry point is a file of its own.
        echo "== src/main.mojo"
        scripts/build-monk.sh "$tmp/monk"
        for example in examples/koan_*.mojo; do
            echo "== $example"
            scripts/build-monk.sh --example "$(basename "$example" .mojo)" "$tmp/example"
        done
        ;;
    test)
        [[ $# -eq 1 ]] || usage
        tmp=$(mktemp -d)
        trap 'rm -rf "$tmp"' EXIT
        # The tests' own files, where Cargo's CARGO_TARGET_TMPDIR held funk's.
        export MONK_TEST_TMP="$tmp/files"
        mkdir "$MONK_TEST_TMP"
        # The driver's tests run the monk executable, as funk's ran Cargo's:
        # the one that build-monk.sh links, with Mojo's runtime in lib/.
        export MONK_BIN="$tmp/monk"
        scripts/build-monk.sh "$MONK_BIN"
        mapfile -t files < <(git ls-files 'tests/mojo/test_*.mojo')
        if [[ ${#files[@]} -eq 0 ]]; then
            echo "check-mojo: no test file in tests/mojo/" >&2
            exit 1
        fi
        if [[ -n "${MOJO_TEST_SHARD:-}" ]]; then
            if ! [[ "$MOJO_TEST_SHARD" =~ ^([1-9][0-9]*)/([1-9][0-9]*)$ ]] ||
                ((BASH_REMATCH[1] > BASH_REMATCH[2])); then
                echo "check-mojo: MOJO_TEST_SHARD must be I/N with 1 <= I <= N, not $MOJO_TEST_SHARD" >&2
                exit 2
            fi
            shard=${BASH_REMATCH[1]} shards=${BASH_REMATCH[2]}
            mapfile -t files < <(printf '%s\n' "${files[@]}" | LC_ALL=C sort |
                awk -v i="$shard" -v n="$shards" '(NR - 1) % n == i - 1')
            echo "check-mojo: shard $MOJO_TEST_SHARD, ${#files[@]} test files"
        fi
        # Resolve the environment once, so that the parallel runs only read it.
        "${mojo[@]}" --version
        # Each run compiles its file, which takes memory: run a few at once.
        jobs=${MOJO_TEST_JOBS:-4}
        status=0
        for f in "${files[@]}"; do
            while [[ $(jobs -rp | wc -l) -ge $jobs ]]; do
                wait -n || true
            done
            log="$tmp/$(basename "$f").log"
            ("${mojo[@]}" run --Werror -I src "$f" >"$log" 2>&1 ||
                echo "check-mojo: $f exited with status $?" >>"$log") &
        done
        wait
        for f in "${files[@]}"; do
            cat "$tmp/$(basename "$f").log"
        done >"$tmp/all.log"
        cat "$tmp/all.log"
        if grep -q '^check-mojo: .* exited with status' "$tmp/all.log"; then
            status=1
        fi
        if [[ -n "${GITHUB_STEP_SUMMARY:-}" ]]; then
            # In CI, the counts also go to the job summary (ADR-2026-11-05-1408).
            if ! python3 -I scripts/suite_summary.py mojo-test "$tmp/all.log" "$status"; then
                status=$((status ? status : 1))
            fi
        fi
        exit "$status"
        ;;
    *) usage ;;
esac
