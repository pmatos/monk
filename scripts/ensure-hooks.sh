#!/usr/bin/env bash
# Install and verify the repository's pre-commit and commit-msg hooks.
# Run during provisioning, before making Git metadata read-only.
set -euo pipefail

if [[ $# -gt 1 || ( $# -eq 1 && "$1" != --check ) ]]; then
    echo "Usage: $0 [--check]" >&2
    exit 2
fi

repo_root=$(git -C "$(dirname "${BASH_SOURCE[0]}")/.." rev-parse --show-toplevel)
cd "$repo_root"

fail() {
    echo "Hook setup failed: $*" >&2
    echo "Do not edit or commit until hook setup succeeds. Provision hooks before mounting Git metadata read-only and provide a writable PRE_COMMIT_HOME cache." >&2
    exit 1
}

command -v pre-commit >/dev/null || fail "Install pre-commit first: uv tool install pre-commit"
[[ -z "${SKIP:-}" ]] || fail "Unset SKIP; required hooks must not be skipped."
if git config --get core.hooksPath >/dev/null; then
    fail "core.hooksPath is overridden; resolve it without disabling or overwriting existing hooks."
fi

hooks_installed() {
    local hook_type hook_path
    for hook_type in pre-commit commit-msg; do
        hook_path=$(git rev-parse --git-path "hooks/$hook_type")
        [[ -x "$hook_path" ]] && grep -q 'pre_commit' "$hook_path" || return 1
    done
}

if [[ "${1:-}" == --check ]]; then
    hooks_installed || fail "This worktree has no verified pre-commit and commit-msg hooks. Run ./scripts/ensure-hooks.sh first."
    exit 0
fi

if hooks_installed; then
    # A provisioned, read-only hooks directory needs no rewrite on resume.
    pre-commit install-hooks || fail "pre-commit could not prepare hook environments."
else
    # Do not use --overwrite: pre-commit preserves/chains existing Git hooks.
    pre-commit install --install-hooks || fail "pre-commit could not install the hooks or their environments."
fi
hooks_installed || fail "pre-commit and commit-msg must both be executable pre-commit hooks."

# The koan-spec, koan-ref-test and koan-round-trip hooks build the Lean code
# (ADR-2026-10-29-2135,
# docs/decisions/testing-and-harness.md#lean-tests-and-the-checks-of-koan-ref).
# A warning, not a failure: a commit that runs none of them can go on. It goes
# to stdout too, because a SessionStart hook that exits 0 shows only stdout.
if ! command -v elan >/dev/null && [[ ! -x "$HOME/.elan/bin/elan" ]]; then
    warning="Warning: elan, the Lean toolchain manager, is not installed.
The koan-spec, koan-ref-test, koan-round-trip, koan-harness and koan-random
hooks need it. A commit that changes lean/, docs/spec/, docs/adrs/,
tests/koan/, src/, examples/, scripts/harness/, pyproject.toml or uv.lock runs
one of them, and so does every full 'pre-commit run --all-files'. The smoke
run before a push runs none of them.
Install it as https://github.com/leanprover/elan#installation says."
    echo "$warning"
    echo "$warning" >&2
fi
# uv installs and runs the Mojo nightly that pyproject.toml and uv.lock pin
# (ADR-2026-10-30-1030), for the mojo-* hooks and for the koan-* hooks that
# build monk through scripts/build-monk.sh.
if ! command -v uv >/dev/null; then
    warning="Warning: uv is not on PATH.
The mojo-format, mojo-build, mojo-test, mojo-probes, mojo-speed,
koan-round-trip, koan-harness and koan-random hooks need it, to install and
run the pinned Mojo. A commit that changes a .mojo file, lean/, tests/koan/,
scripts/harness/, pyproject.toml or uv.lock runs one of them, and so does
every full 'pre-commit run --all-files'. The smoke run before a push runs
mojo-format.
Install uv as https://docs.astral.sh/uv/getting-started/installation/ says."
    echo "$warning"
    echo "$warning" >&2
fi
# monk build needs GNU as and ld on an x86-64 Linux host
# (docs/decisions/x86-64-backend.md#assembly-and-linking). The mojo-test,
# mojo-speed, koan-harness and koan-random hooks run it, and mojo-probes runs
# as.
host=$(uname -sm)
as_version=$(as --version 2>/dev/null || true)
ld_version=$(ld --version 2>/dev/null || true)
binutils_problem=""
if [[ "$host" != "Linux x86_64" ]]; then
    binutils_problem="This host is $host."
elif [[ "${as_version%%$'\n'*}" != "GNU assembler"* ]]; then
    binutils_problem="as is missing or is not GNU as."
elif [[ "${ld_version%%$'\n'*}" != "GNU ld"* ]]; then
    binutils_problem="ld is missing or is not GNU ld."
fi
if [[ -n "$binutils_problem" ]]; then
    warning="Warning: $binutils_problem
monk build and the mojo-test, mojo-speed, mojo-probes, koan-harness and
koan-random hooks, which run on every full 'pre-commit run --all-files' but not
in the smoke run before a push, need GNU binutils (as and ld) on an x86-64
Linux host. Install binutils with your system's package manager, or work on
such a host."
    echo "$warning"
    echo "$warning" >&2
fi
# The mojo-speed hook counts monk's instructions under cachegrind
# (ADR-2026-11-09-1645), and mojo-probes checks that cachegrind can count a
# Mojo program's.
if ! command -v valgrind >/dev/null; then
    warning="Warning: valgrind is not on PATH.
The mojo-speed and mojo-probes hooks need it. A commit that changes src/,
probes/, pyproject.toml or uv.lock runs one of them, and so does every full
'pre-commit run --all-files'. The smoke run before a push runs neither.
Install valgrind with your system's package manager."
    echo "$warning"
    echo "$warning" >&2
fi
echo "Repository hooks and environments are installed and verified."
