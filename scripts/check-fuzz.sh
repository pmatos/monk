#!/usr/bin/env bash
# Fuzzes monk's parser and verifier with AFL++ in QEMU mode (pmatos/monk#16,
# docs/decisions/testing-and-harness-generated.md#fuzzing), then has koan-ref
# fmt read every input the fuzzer kept. The manual-stage hook koan-fuzz calls
# it, in the nightly workflow.
#
# Usage: scripts/check-fuzz.sh [SECONDS]
#   SECONDS  how long to fuzz each target (default 600)
#
# Mojo code cannot be instrumented when it is compiled, so AFL++ runs the
# targets, examples/koan_fuzz_parse.mojo and koan_fuzz_verify.mojo, under its
# QEMU mode, with the QEMU 10 backend, afl-qemu-bridge: Mojo's runtime
# libraries use AVX, which the QEMU 5.2 of afl-qemu-trace cannot run.
# scripts/harness/afl.py builds AFL++ once, at pinned commits, into ~/.cache;
# it needs ninja, pkg-config, Python's venv and GLib's development files.
# Each run starts from the modules of tests/koan/canonical and the inputs
# that earlier runs kept in fuzz/corpus/TARGET/, and keeps its new inputs
# there. A crash or a hang leaves its input in fuzz/artifacts/TARGET/. Fix the
# bug, then keep the input with scripts/harness/fuzz_to_corpus.py.
set -euo pipefail

seconds=${1:-600}
if [[ $# -gt 1 || ! $seconds =~ ^[0-9]+$ ]]; then
    echo "Usage: $0 [SECONDS]" >&2
    exit 2
fi

repo_root=$(git -C "$(dirname "${BASH_SOURCE[0]}")/.." rev-parse --show-toplevel)
cd "$repo_root"

# koan-ref and the targets run code from this repository; keep CI tokens
# away.
unset GH_TOKEN GITHUB_TOKEN

if ! python3 -c 'import sys; sys.exit(sys.version_info < (3, 11))'; then
    echo "The harness needs Python 3.11 or later, for tomllib." >&2
    exit 1
fi
afl=$(python3 scripts/harness/afl.py)

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
scripts/build-spec.sh --lean
# QEMU emulates AVX2 but not AVX-512, so the targets are built for a CPU
# that has neither, whatever the host.
for target in parse verify; do
    MONK_TARGET_CPU=x86-64-v2 scripts/build-monk.sh --example "koan_fuzz_$target" "$tmp/$target"
done

# No core files: a crash is an input, and the signal says enough.
ulimit -c 0
export AFL_PATH=$afl AFL_QEMU_MODE=bridge AFL_NO_UI=1 AFL_SKIP_CPUFREQ=1 AFL_NO_AFFINITY=1
# Where cores go is the host's business, not the fuzzer's.
export AFL_I_DONT_CARE_ABOUT_MISSING_CRASHES=1
# afl-qemu-bridge ends with exit status 1, not by the signal, when its guest
# dies by SIGILL, SIGSEGV or SIGFPE; only SIGABRT comes through. A failed
# check of monk's traps, and a stack overflow is a SIGSEGV, so exit status 1
# counts as a crash. A target exits with 1 itself only when it
# cannot read its input, which AFL++ writes.
export AFL_CRASH_EXITCODE=1

# Copies each input that AFL++ found in its directory FROM to the directory
# TO, unless it is there already, named PREFIX and then the SHA-1 of its
# bytes, as libFuzzer names its inputs, and prints each one's path. The
# seeds, which AFL++ marks "orig", stay out.
keep() {
    local from=$1 to=$2 prefix=$3 f path
    for f in "$from"/id:*; do
        [[ -f $f && $f != *,orig:* ]] || continue
        path=$to/$prefix$(sha1sum <"$f" | cut -d' ' -f1)
        [[ -e $path ]] || cp "$f" "$path"
        echo "$path"
    done
}

status=0
texts=()
for target in parse verify; do
    corpus=fuzz/corpus/$target
    artifacts=fuzz/artifacts/$target
    out=$tmp/out-$target
    mkdir -p "$corpus" "$artifacts" "$tmp/seeds-$target"
    cp tests/koan/canonical/*.koan "$tmp/seeds-$target/"
    find "$corpus" -maxdepth 1 -type f -exec cp -t "$tmp/seeds-$target" {} +
    echo "== $target: fuzzing for $seconds s"
    # An input that runs for 10 s is a hang, as one that runs past
    # libFuzzer's timeout was.
    if ! "$afl/afl-fuzz" -Q -t 10000 -V "$seconds" -i "$tmp/seeds-$target" \
        -o "$out" -- "$tmp/$target" @@ | tee "$tmp/afl-$target.log"; then
        echo "check-fuzz: afl-fuzz failed on $target" >&2
        status=1
    fi
    # afl-fuzz only warns when a seed crashes or hangs, and leaves it out.
    while read -r kind name; do
        seed=$tmp/seeds-$target/$name
        path=$artifacts/$kind-$(sha1sum <"$seed" | cut -d' ' -f1)
        cp "$seed" "$path"
        echo "check-fuzz: $target: the seed $name gives a $kind; kept as $path" >&2
        status=1
    done < <(sed -nE "s/.*Test case 'id:[0-9]+,time:0,execs:0,orig:(.*)' results in a (crash|timeout).*/\2 \1/p" \
        "$tmp/afl-$target.log")
    stats=$out/default/fuzzer_stats
    if [[ ! -r $stats ]]; then
        echo "check-fuzz: afl-fuzz wrote no statistics for $target" >&2
        status=1
        continue
    fi
    grep -E '^(run_time|execs_done|execs_per_sec|corpus_count|saved_crashes|saved_hangs) ' "$stats"
    before=$(find "$corpus" -maxdepth 1 -type f | wc -l)
    keep "$out/default/queue" "$corpus" "" >/dev/null
    after=$(find "$corpus" -maxdepth 1 -type f | wc -l)
    echo "$target: kept $((after - before)) new inputs in $corpus"
    while read -r path; do
        echo "check-fuzz: $target crashed on $path:" >&2
        "$tmp/$target" "$path" 2>&1 | head -n 20 >&2 || true
        status=1
    done < <(keep "$out/default/crashes" "$artifacts" crash-)
    while read -r path; do
        echo "check-fuzz: $target hung on $path" >&2
        status=1
    done < <(keep "$out/default/hangs" "$artifacts" timeout-)
    texts+=(--texts "$corpus")
done
python3 scripts/harness/programs.py --koan-ref "$repo_root/lean/.lake/build/bin/koan-ref" \
    "${texts[@]}" || status=$?
exit "$status"
