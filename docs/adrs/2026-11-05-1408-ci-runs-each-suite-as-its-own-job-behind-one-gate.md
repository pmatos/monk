# CI runs each suite of hooks as its own job, and a gate job named pre-commit needs them all

Status: accepted
Tier: direction; area: process

## Decision

- Every check is a hook of `.pre-commit-config.yaml`. CI runs each suite of
  hooks as its own job of `.github/workflows/ci.yml`, each its own check:
  `static`, `lean`, `lean-test`, `mojo`, `mojo-test`, `cross`, `harness`
  and `random`. The suites run in parallel. A slow hook that does not need
  another's output runs in a job of its own rather than wait for it:
  `koan-ref-test` needs only `lean/`, so it does not wait in `lean` for
  `koan-spec` to render the document, and `koan-round-trip`, `koan-harness`
  and `koan-random` each have a job. `mojo-test` runs in two shards, a matrix
  that sets only `MOJO_TEST_SHARD`.
- One step per hook, in one form:
  `uvx pre-commit@4.6.2 run ID --all-files --verbose --show-diff-on-failure`.
  Slow hooks add `--hook-stage manual`. Each step runs even when one before
  it failed. No job sets `SKIP`.
- A gate job, `pre-commit`, needs every suite job, always runs, and passes
  only when each of them succeeded. It keeps the name of the check that the
  ruleset requires (ADR-2026-10-28-0725).
- The `ci-hooks` hook (`scripts/check_ci_hooks.py`) fails when the config,
  the workflows' steps and the gate disagree. So a new hook needs a step in
  one job, and a new job a place in the gate's `needs`. The page lists each
  case it checks.
- In CI, each test suite writes its counts to the job summary and to the log.
  The `mojo-speed` hook's counts can fail only in CI (ADR-2026-11-09-1645).
- Local commits run the fast hooks. Before a push, an agent runs the smoke
  test, `pre-commit run --all-files --hook-stage pre-push`. The slow hooks use
  the `manual` stage, which PR CI and the merge queue select.

The human asked on 2026-11-05, in pmatos/funk#148, for one CI job per suite, each its own
check, with each suite's counts in the job summary and the log. They ruled
the smoke test on 2026-11-12, in pmatos/funk#346, and moved the slow suites off
local commits on 2026-12-11 in [#330](https://github.com/pmatos/monk/issues/330).
They approved the `lean-test` job on 2026-11-09 ([#58](https://github.com/pmatos/monk/issues/58)), and splitting the
cross-language suite and sharding `mojo-test` on 2026-12-23, for
[PR 359](https://github.com/pmatos/monk/pull/359).
What each job holds, the counts, the
caches and the smoke test are on
[process-ci.md](../decisions/process-ci.md).

## Why

One job ran every hook, and pre-commit hides a passing hook's output. A pull
request showed one check, with no counts, and the human read it as "zero tests
running in CI". Parallel suites also make a run as long as its slowest job,
not the sum: the first run of this layout took 10 min 32 s, against 19 min
36 s for one job.

## Rejected alternatives

- **Require each suite's check in the ruleset.** Every new job would need a
  ruleset change; the gate needs none.
- **One step that loops over a job's hooks.** The step would not show which
  hook failed, and `ci-hooks` would have to parse the loop.
- **`koan-ref-test` after `koan-spec` in `lean`.** It waited 20 to 40
  minutes for a document it does not read.
- **`koan-ref-test` in `cross`.** `cross` was already the slowest job.
- **A matrix over suites.** Its setup steps would branch on the matrix, and
  its hook lists would reach `run` through expressions.
- **Hand the built `lean/` to `cross` as an artifact.** `cross` would wait for
  `lean`, so the run would take longer.
- **A full `pre-commit run --all-files` before every push.** It took 20
  minutes or more, and CI runs it again.
- **Slow suites on every local commit.** They can take hours and both PR CI
  and the merge queue already run them.
