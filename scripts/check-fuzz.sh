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
# It runs them in QEMU's persistent mode (pmatos/monk#119), which calls each
# target's function run again for each input, in one process, instead of
# starting Mojo's runtime again under QEMU for each. Before it fuzzes a
# target, it checks that the loop is in place: an abort planted in a later
# input is caught, and the inputs run at least ten times as fast as a fresh
# process each would.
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

# Sets loop[$1] to the address in QEMU's guest of the function run of the
# target $1, the body of the persistent loop, and fresh_ns[$1] to how long a
# fresh process of it takes to check the input $2. The address is the one in
# the file, moved by where QEMU loads the file, which afl-qemu-bridge
# reports as the entry point it hooks.
find_loop() {
    local target=$1 input=$2 bin=$tmp/$1 name=koan_fuzz_$1 sym entry loaded start
    sym=$(nm --defined-only "$bin" | sed -nE "s/^([0-9a-f]+) [tT] $name::run\(.*/\1/p")
    if [[ -z $sym || $sym == *$'\n'* ]]; then
        echo "check-fuzz: no single function $name::run in $bin" >&2
        return 1
    fi
    entry=$(readelf -h "$bin" | sed -nE 's/^ *Entry point address: *(0x[0-9a-f]+)$/\1/p')
    start=$(date +%s%N)
    loaded=$(AFL_DEBUG=1 "$afl/afl-qemu-bridge" "$bin" "$input" 2>&1 >/dev/null |
        sed -nE 's/^\[AFL\] entrypoint: (0x[0-9a-f]+) .*/\1/p')
    fresh_ns[$target]=$(($(date +%s%N) - start))
    if [[ -z $entry || -z $loaded ]]; then
        echo "check-fuzz: cannot tell where QEMU loads $bin" >&2
        return 1
    fi
    loop[$target]=$(printf '0x%x' $((loaded - entry + 0x$sym)))
}

# Checks the persistent loop of the target $1 in $tmp/plant-$1: three seeds
# that pass, and then one that holds the planted text, which must crash.
# A crash in a later input must still reach AFL++, and the inputs must run
# at least ten times as fast as fresh processes, or the loop is not there.
check_loop() {
    local target=$1 dir=$tmp/plant-$1 stats execs_per_sec crashed
    mkdir -p "$dir/seeds"
    cp -t "$dir/seeds" "${canonical[@]:0:3}"
    printf '%s\n' "$plant" >"$dir/seeds/zz-planted.koan"
    if ! MONK_FUZZ_PLANT=$plant "$afl/afl-fuzz" -Q -t 10000 -V 15 -i "$dir/seeds" \
        -o "$dir/out" -- "$tmp/$target" @@ >"$dir/afl.log" 2>&1; then
        echo "check-fuzz: afl-fuzz failed on $target with a planted abort:" >&2
        tail -n 20 "$dir/afl.log" >&2
        return 1
    fi
    crashed=$(sed -nE "s/.*Test case 'id:[0-9]+,time:0,execs:0,orig:(.*)' results in a crash.*/\1/p" \
        "$dir/afl.log")
    if [[ -z $crashed ]]; then
        echo "check-fuzz: $target: AFL++ saw no crash on zz-planted.koan," \
            "which holds the planted abort" >&2
        return 1
    elif [[ $crashed != zz-planted.koan ]]; then
        echo "check-fuzz: $target: crashed on ${crashed//$'\n'/, } and not only on" \
            "zz-planted.koan, which holds the planted abort" >&2
        return 1
    fi
    stats=$dir/out/default/fuzzer_stats
    execs_per_sec=$(sed -nE 's/^execs_per_sec *: *([0-9]+).*/\1/p' "$stats")
    if ((${execs_per_sec:-0} * fresh_ns[$target] < 10 * 1000000000)); then
        echo "check-fuzz: $target ran ${execs_per_sec:-0} inputs a second, where a" \
            "fresh process takes $((fresh_ns[$target] / 1000000)) ms: the persistent" \
            "loop is not running" >&2
        return 1
    fi
    echo "$target: the persistent loop caught the planted abort, at" \
        "$execs_per_sec inputs a second; a fresh process takes" \
        "$((fresh_ns[$target] / 1000000)) ms"
}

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

# The text on which the targets' abort_if_planted aborts in check_loop,
# which sets MONK_FUZZ_PLANT; the night's runs do not.
plant=monk-fuzz-planted-abort
declare -A loop fresh_ns
canonical=(tests/koan/canonical/*.koan)
for target in parse verify; do
    find_loop "$target" "${canonical[0]}" || exit 1
done
# Each time run returns, QEMU enters it again with the registers of its
# first call, its argument among them. QEMU does not restore memory:
# AFL_QEMU_PERSISTENT_MEM, which does, ran five times slower and reported
# crashes that a fresh process did not have. After 10000 inputs, AFL++
# starts a fresh process, which bounds what a leak can pile up.
export AFL_QEMU_PERSISTENT_GPR=1 AFL_QEMU_PERSISTENT_CNT=10000
for target in parse verify; do
    AFL_QEMU_PERSISTENT_ADDR=${loop[$target]} check_loop "$target" || exit 1
done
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
    if ! AFL_QEMU_PERSISTENT_ADDR=${loop[$target]} "$afl/afl-fuzz" -Q -t 10000 \
        -V "$seconds" -i "$tmp/seeds-$target" -o "$out" -- "$tmp/$target" @@ |
        tee "$tmp/afl-$target.log"; then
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
    grep -E '^(run_time|execs_done|execs_per_sec|stability|corpus_count|saved_crashes|saved_hangs) ' "$stats"
    before=$(find "$corpus" -maxdepth 1 -type f | wc -l)
    keep "$out/default/queue" "$corpus" "" >/dev/null
    after=$(find "$corpus" -maxdepth 1 -type f | wc -l)
    echo "$target: kept $((after - before)) new inputs in $corpus"
    # A crash that a fresh process does not have came from what an earlier
    # input left in the persistent loop's process, or from QEMU.
    while read -r path; do
        echo "check-fuzz: $target crashed on $path:" >&2
        if "$tmp/$target" "$path" >"$tmp/rerun" 2>&1; then
            echo "check-fuzz: $target does not crash on $path in a process of its" \
                "own: an earlier input in the persistent loop, or QEMU, made it crash" >&2
        else
            head -n 20 "$tmp/rerun" >&2
        fi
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
