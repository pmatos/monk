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
cd "$project"
exec uv run --locked --group mojo mojo build --Werror \
    ${MONK_TARGET_CPU:+--target-cpu "$MONK_TARGET_CPU"} -I "$src" \
    -D MONK_ROOT="$root" -o "$output" "$main"
