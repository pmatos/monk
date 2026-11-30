#!/usr/bin/env bash
# Stage 0 of the port (#1): checks that the pinned Mojo compiler does what
# the port needs. It runs each probe in probes/stage0/, feeds raw bytes to
# the stdin probe and checks its exit code, then builds a probe for a CPU
# without AVX-512 and counts its instructions under cachegrind, as the speed
# check will.
set -euo pipefail

repo_root=$(git -C "$(dirname "${BASH_SOURCE[0]}")/.." rev-parse --show-toplevel)
cd "$repo_root"

mojo=(uv run --locked --group mojo mojo)
"${mojo[@]}" --version

for probe in ints enum match system types; do
    echo "== probes/stage0/$probe.mojo"
    "${mojo[@]}" run --Werror probes/stage0/$probe.mojo
done

echo "== probes/stage0/enum_missing_case.mojo, which --Werror must reject"
if "${mojo[@]}" run --Werror probes/stage0/enum_missing_case.mojo >/dev/null 2>&1; then
    echo "a match that misses a case compiled under --Werror" >&2
    exit 1
fi

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

echo "== probes/stage0/stdin.mojo"
"${mojo[@]}" build -o "$tmp/stdin" probes/stage0/stdin.mojo
status=0
got=$(printf 'ab\377\000\n' | "$tmp/stdin") || status=$?
if [[ $status -ne 3 || $got != "97 98 255 0 10 " ]]; then
    echo "stdin probe: exit $status, printed '$got'" >&2
    exit 1
fi

echo "== cachegrind"
"${mojo[@]}" build --target-cpu x86-64-v3 -o "$tmp/ints" probes/stage0/ints.mojo
valgrind --tool=cachegrind --cache-sim=no --cachegrind-out-file=/dev/null \
    "$tmp/ints" 2>&1 | tee "$tmp/cg.log"
grep -q 'I *refs' "$tmp/cg.log"
