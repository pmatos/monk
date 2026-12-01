#!/bin/sh
# Builds the monk executable into the path given as the only argument.
#
# The sources are the packages under src/ of the checkout that holds this
# script, and its entry point, src/main.mojo; MONK_SRC names another
# directory of them. uv runs from the checkout, or from MONK_PROJECT, the
# directory of monk's pyproject.toml.
set -eu
if [ "$#" -ne 1 ]; then
    echo "usage: $0 OUTPUT" >&2
    exit 2
fi
root=$(cd "$(dirname "$0")/.." && pwd)
src=${MONK_SRC:-$root/src}
project=${MONK_PROJECT:-$root}
case $1 in
/*) output=$1 ;;
*) output=$(pwd)/$1 ;;
esac
cd "$project"
exec uv run --locked --group mojo mojo build --Werror -I "$src" -o "$output" "$src/main.mojo"
