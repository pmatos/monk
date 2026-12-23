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
# The executable runs without the Mojo install (#5). Mojo's runtime,
# libKGENCompilerRTShared.so and the libraries of Mojo's that it loads, are
# copied into lib/ beside OUTPUT, which finds them there through its run
# path, $ORIGIN/lib. mojo build links a program with cc against that runtime
# and an absolute run path into the Mojo install, and -Xlinker only adds a
# run path after that one. So Mojo compiles the program to an object file,
# and this script runs the same cc link with the relative run path alone.
# The build fails when OUTPUT would load a library from the Mojo install, or
# finds one nowhere. The human ruled on 2026-12-23 (#5) that monk ships
# Mojo's runtime, not a copy of its functions in C. CC names the C compiler.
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
outlib=$(dirname "$output")/lib
cc=${CC:-cc}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$project"
uv run --locked --group mojo mojo build --Werror --emit object \
    ${MONK_TARGET_CPU:+--target-cpu "$MONK_TARGET_CPU"} -I "$src" \
    -D MONK_ROOT="$root" -o "$tmp/program.o" "$main"

# The Mojo install's libraries, in the environment that uv runs mojo from.
purelib=$(uv run --locked --group mojo python3 -c \
    'import sysconfig; print(sysconfig.get_path("purelib"))')
mojolib=$purelib/modular/lib
runtime=$mojolib/libKGENCompilerRTShared.so
if [ ! -f "$runtime" ]; then
    echo "build-monk.sh: Mojo's runtime is not at $runtime" >&2
    exit 1
fi

# The runtime and each library of the Mojo install that it loads. A file in
# lib/ is replaced by a rename, so that a monk that is running keeps the
# file it mapped.
mkdir -p "$outlib"
{
    echo "$runtime"
    ldd "$runtime" | awk -v dir="$mojolib/" \
        'index($3, dir) == 1 { print $3 }'
} >"$tmp/libraries"
while read -r library; do
    copy=$outlib/$(basename "$library")
    if ! cmp -s "$library" "$copy"; then
        cp "$library" "$tmp/copy"
        mv -f "$tmp/copy" "$copy"
    fi
done <"$tmp/libraries"

# The link that mojo build runs, with the run path $ORIGIN/lib, which the
# dynamic loader expands, not the shell.
# shellcheck disable=SC2016
rpath='$ORIGIN/lib'
"$cc" -o "$tmp/program" "$tmp/program.o" "$runtime" \
    -Wl,-rpath,"$rpath" -Wl,-rpath-link,"$mojolib" -Wl,--gc-sections -lm

runpath=$(LC_ALL=C readelf -d "$tmp/program" |
    sed -n 's/.*(RUNPATH).*\[\(.*\)\]$/\1/p')
if [ "$runpath" != "$rpath" ]; then
    echo "build-monk.sh: $output has the run path '$runpath', not '$rpath'" >&2
    exit 1
fi
mv -f "$tmp/program" "$output"
bad=$(ldd "$output" | awk -v dir="$mojolib/" \
    'index($3, dir) == 1 || /not found/')
if [ -n "$bad" ]; then
    echo "build-monk.sh: $output would load these from the Mojo install," >&2
    echo "or finds them nowhere:" >&2
    echo "$bad" >&2
    exit 1
fi
