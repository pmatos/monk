#!/usr/bin/env bash
# Replays every declaration of lean/ through Lean's kernel, from scratch
# (ADR-2026-10-30-1452). `#check_axioms` reads the environment that the
# elaborator built; this checks that environment again with the toolchain's
# own `leanchecker`, so a declaration that reached it without the kernel,
# by `debug.skipKernelTC` or by a metaprogram, fails here. `KoanCheck`
# imports every module of lean/, and `--fresh` replays its imports too, Lean's
# own included. The human ruled on 2026-12-05 that it runs nightly, not on
# each pull request (docs/proof-trust.md); the koan-kernel-replay hook of the
# manual stage calls it, and the nightly workflow runs that hook.
set -euo pipefail

repo_root=$(git -C "$(dirname "${BASH_SOURCE[0]}")/.." rev-parse --show-toplevel)
"$repo_root/scripts/build-spec.sh" --lean

if ! command -v elan >/dev/null && [[ -x "$HOME/.elan/bin/elan" ]]; then
    PATH="$HOME/.elan/bin:$PATH"
fi
cd "$repo_root/lean"
lake env leanchecker --fresh KoanCheck
echo "The kernel accepts every declaration of lean/."
