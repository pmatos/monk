#!/usr/bin/env bash
# Builds monk and koan-ref and starts the koan explorer on this machine
# (docs/decisions/testing-and-harness-explorer.md#the-koan-explorer).
# Usage: scripts/explorer.sh [--no-build] [--port N]
# [--timeout SECONDS]. --no-build uses the tools already built: target/monk
# and lean/.lake/build/bin/koan-ref. scripts/build-monk.sh builds monk with
# the pinned Mojo, which uv installs on first use.
set -euo pipefail

repo_root=$(git -C "$(dirname "${BASH_SOURCE[0]}")/.." rev-parse --show-toplevel)
cd "$repo_root"

# The explorer runs what is typed into it; keep CI tokens away.
unset GH_TOKEN GITHUB_TOKEN
if ! python3 -c 'import sys; sys.exit(sys.version_info < (3, 11))'; then
    echo "The explorer needs Python 3.11 or later, for tomllib." >&2
    exit 1
fi

monk=$repo_root/target/monk
if [[ "${1:-}" == --no-build ]]; then
    shift
else
    scripts/build-spec.sh --lean
    mkdir -p target
    scripts/build-monk.sh "$monk"
fi

PYTHONPATH=scripts/harness exec python3 -m explorer \
    --monk "$monk" \
    --koan-ref "$repo_root/lean/.lake/build/bin/koan-ref" "$@"
