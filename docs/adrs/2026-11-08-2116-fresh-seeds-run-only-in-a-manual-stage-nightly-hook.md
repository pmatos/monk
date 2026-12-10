# Fresh seeds run only in a nightly workflow, through a manual-stage hook

Status: accepted
Tier: direction; area: testing-and-harness

## Decision

The human ruled on 2026-11-08, in pmatos/funk#165, that pull requests run fixed seeds and
that only a nightly job draws fresh ones.

In monk, `koan-random` and the nightly workflow with `koan-random-nightly`
came back with [#15](https://github.com/pmatos/monk/issues/15). Fuzzing came
back with [#16](https://github.com/pmatos/monk/issues/16), by AFL++ in QEMU
mode, which the human ruled on 2026-11-30, in
[#1](https://github.com/pmatos/monk/issues/1), to replace cargo-fuzz.

- `koan-random-nightly` and `koan-fuzz` are hooks of the `manual` stage in
  `.pre-commit-config.yaml`. `.github/workflows/nightly.yml` runs them with
  `--hook-stage manual`, daily and on request. No pull request runs them.
- `koan-random-nightly` is `scripts/check-random-programs.sh --fresh 5000`, the
  script of `koan-random` with a larger budget and a new first seed, which it
  prints. The nightly workflow runs it in two parallel jobs, 10,000 fresh
  seeds in all, so that each job stays under its time limit once the world
  modules are judged against native code (the human's ruling of 2026-12-09
  on #47, option A), and runs `koan-fuzz` in a third job.
- A failure prints the seeds to replay, as
  `scripts/check-random-programs.sh SEED...`, and fails the workflow. Nothing
  files an issue.
- Each failure's seed joins `scripts/harness/regression_seeds.txt`, which every
  pull request runs. A seed names a program only for the generator of its day,
  so the failing program also joins `tests/koan/` as a test.

## Why

A fresh seed on each pull request would break "a local pass predicts a CI pass"
(ADR-2026-11-05-1408), and its failure could land on an unrelated pull request.
Keeping the nightly checks as hooks keeps every check in one list, so
`ci-hooks` checks them, and only the schedule sits outside `ci.yml`.

## Rejected alternatives

- **Fresh seeds on every pull request.** A local pass would no longer predict a
  CI pass.
- **A nightly job that calls the script directly**, as a recorded exception to
  the one list of checks, as the ruling allowed. The manual stage keeps the
  exception smaller.
