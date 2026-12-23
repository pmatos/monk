#!/bin/sh
# Builds the monk executable into the path given as the last argument, or,
# with --example NAME, the program examples/NAME.mojo: one of the programs
# that print what the cross-language hooks check (scripts/check-koan-ref.sh,
# check-harness.sh and check-random-programs.sh).
#
# The sources are the packages under src/ of the checkout that holds this
# script, and its entry point, src/main.mojo; MONK_SRC names another
# directory of them. uv runs from the checkout, or from MONK_PROJECT, the
# directory of monk's pyproject.toml. An example reads tests/koan/ of the
# checkout, whose root it gets at build time as MONK_ROOT. MONK_TARGET_CPU
# names the CPU to compile for, in place of the host's: check-fuzz.sh builds
# its targets for one that QEMU emulates.
#
# The executable needs libc only, not the Mojo install (#5). Mojo compiles
# the program to an object file, and cc links it with
# src/monk_sys/mojo_runtime.c, monk's own copy of the functions of Mojo's
# runtime that it calls, in place of libKGENCompilerRTShared.so. The build
# fails when the object calls a runtime function that the copy leaves out,
# as a new Mojo build may, and when the executable needs a library other
# than libc. CC names the C compiler (cc).
set -eu
usage() {
    echo "usage: $0 [--example NAME] OUTPUT" >&2
    exit 2
}
root=$(cd "$(dirname "$0")/.." && pwd)
src=${MONK_SRC:-$root/src}
project=${MONK_PROJECT:-$root}
main=$src/main.mojo
if [ "${1-}" = --example ]; then
    [ "$#" -eq 3 ] || usage
    case $2 in
    "" | */* | .*) usage ;;
    esac
    main=$root/examples/$2.mojo
    shift 2
fi
[ "$#" -eq 1 ] || usage
case $1 in
/*) output=$1 ;;
*) output=$(pwd)/$1 ;;
esac
runtime=$src/monk_sys/mojo_runtime.c
cc=${CC:-cc}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$project"
uv run --locked --group mojo mojo build --Werror --emit object \
    ${MONK_TARGET_CPU:+--target-cpu "$MONK_TARGET_CPU"} -I "$src" \
    -D MONK_ROOT="$root" -o "$tmp/program.o" "$main"
"$cc" -std=c11 -O2 -Wall -Wextra -Werror -c -o "$tmp/runtime.o" "$runtime"

# Mojo's runtime functions are the KGEN_ ones.
nm -u "$tmp/program.o" | awk '$1 == "U" && $2 ~ /^KGEN_/ { print $2 }' |
    sort >"$tmp/called"
nm --defined-only "$tmp/runtime.o" | awk '$2 == "T" { print $3 }' |
    sort >"$tmp/defined"
missing=$(comm -23 "$tmp/called" "$tmp/defined")
if [ -n "$missing" ]; then
    echo "build-monk.sh: $main calls functions of Mojo's runtime that" >&2
    echo "$runtime does not define. Add each one there:" >&2
    echo "$missing" >&2
    exit 1
fi

"$cc" -o "$tmp/program" "$tmp/program.o" "$tmp/runtime.o"
needed=$(LC_ALL=C readelf -d "$tmp/program" |
    sed -n 's/.*(NEEDED).*\[\(.*\)\]$/\1/p' | grep -v -x 'libc\.so\.6' || true)
if [ -n "$needed" ]; then
    echo "build-monk.sh: $output would need libraries other than libc:" >&2
    echo "$needed" >&2
    exit 1
fi
mv "$tmp/program" "$output"
