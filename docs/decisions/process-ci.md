# Current decisions: CI and its checks

This page continues [process.md](process.md). It says how CI runs monk's checks,
what an agent runs locally before a push, how the suites report their counts,
how agents coordinate pull requests, and what CI caches. When this page and an
ADR disagree, the page wins, and the ADR is fixed or deleted
(ADR-2026-11-09-1610).

## Suites and the gate

Every check is a hook of `.pre-commit-config.yaml`. CI runs each suite of hooks
as its own job in `.github/workflows/ci.yml` (ADR-2026-11-05-1408). Each job is
its own check. The suites run in parallel, so a run takes as long as its slowest
job. The human asked for this on 2026-11-05, in pmatos/funk#148: one CI job per suite, each
its own check, with each suite's counts in the job summary and in the log. The
jobs are:

- `static`, "Static checks". Its hooks include `file-size-budget`, `adr-ids`,
  `g0` and `ci-hooks`. They also include `typos`, `ruff-check`, `shellcheck`,
  `actionlint` and `zizmor`. Only the `zizmor` step holds `GH_TOKEN`.
  It also holds `mojo-speed-test`, `mojo-placeholders`, `mojo-unsafe`,
  `mojo-code-test`, `koan-harness-test` and `coverage-matrix`.
- `lean`, "Lean suite". It holds `koan-spec`. It installs elan
  and the pinned Lean toolchain. It restores the Verso build and is the one job
  that saves it.
- `lean-test`, "Lean test suite". It holds `koan-ref-test`, which needs only
  `lean/`, and builds `lean/` again, so it does not wait for `koan-spec` to
  render the document. The human approved this performance ticket on
  2026-11-09, in pmatos/funk#257
  ([#58](https://github.com/pmatos/monk/issues/58)). Rejected: running it in
  `cross`, already the slowest job.
- `mojo`, "Mojo suite". It holds `mojo-probes`, `mojo-format`, `mojo-build`
  and `mojo-speed`. It installs uv, GNU binutils and valgrind,
  and uv installs the pinned Mojo (ADR-2026-10-30-1030).
- `mojo-test`, "Mojo test suite", holds `mojo-test` in two shards, a matrix
  that sets only `MOJO_TEST_SHARD` (`1/2`, `2/2`): each runs every second test
  file. It installs what `mojo` does.
- `cross`, "Round-trip suite", `harness`, "Harness suite", and `random`,
  "Generated programs suite", hold `koan-round-trip`, `koan-harness` and
  `koan-random`, which run monk beside `koan-ref`. Each installs both
  toolchains, binutils, `gcc` and `make`, and builds `lean/` and monk again.
  `koan-harness` builds Berkeley TestFloat
  ([testing-and-harness-float-references.md](testing-and-harness-float-references.md#the-testfloat-check)).

The human approved splitting the cross-language suite and sharding `mojo-test`
on 2026-12-23, for [PR 359](https://github.com/pmatos/monk/pull/359), when they
took 35 to 64 and 30 to 39 minutes and set each run's length.

No job compares monk with funk. The human ruled on 2026-12-01, in
[#1](https://github.com/pmatos/monk/issues/1) and
[#7](https://github.com/pmatos/monk/issues/7), that the comparison with funk
runs locally, not in CI, and that monk's code and CI do not reference funk's
repository. Links to funk's records, such as `pmatos/funk#N`, stay. Rejected:
a CI job that builds funk on every pull request, which took about 90 minutes
locally.

`conventional-pre-commit`, a `commit-msg` hook, runs in `pr-title.yml` instead
([process.md](process.md#how-a-change-reaches-main)).

Rejected: one job that runs every hook. pre-commit hides a passing hook's
output, so a pull request showed one check and no counts. Rejected: handing the
built `lean/` to `cross` as an artifact. `cross` would wait for `lean`, and the
run would take longer.

Each hook is one step running
`uvx pre-commit@4.6.2 run ID --all-files --verbose --show-diff-on-failure`.
A slow hook's step adds `--hook-stage manual`.
Each step runs even when one before it failed. `--verbose` prints a hook's
output and time when it passes. No job sets `SKIP`.

Rejected: one step that loops over a job's hooks. The step would not show which
hook failed, and `ci-hooks` would have to parse the loop. Rejected: a matrix
over suites. Its setup steps would branch on the matrix, and its hook lists
would reach `run` through expressions. A matrix that only shards one hook, as
`mojo-test` does, keeps one step and one hook list.

The job `pre-commit` is a gate. It needs every suite job and always runs. It
passes only when each suite job succeeded. A suite that failed, was cancelled or
was skipped fails it. It keeps the name of the required check, so a new job
needs no ruleset change.

Rejected: requiring each suite's check in the ruleset. Every new job would then
need a ruleset change.

The `ci-hooks` hook, `scripts/check_ci_hooks.py`, reads the config and every
workflow. It fails in each of these cases:

- a hook runs in no step, or in more than one;
- a hook runs outside `ci.yml`, with exceptions for the PR title and nightly hooks;
- a step runs an id that is not a hook, or no id;
- a file-based hook runs without `--all-files`;
- a command uses a stage the hook does not support, including the default
  `pre-commit` stage when `--hook-stage` is absent;
- anything sets `SKIP`;
- the gate does not need every other job of `ci.yml`, or does not always run.

So a new hook needs a step in one job of `ci.yml`. A new job needs a place in
the gate's `needs`. The lists above name some of each job's hooks. `ci.yml`
holds every step.

Each job installs its own toolchain, so a run uses more runner minutes than
one job did. On a pull request the Lean build starts from `main`'s
([Lean builds](#lean-builds)). `--verbose` makes the logs long: they hold the
output of the Mojo tests and the Lean build.

`koan-random-nightly` and `koan-fuzz` are hooks of the `manual` stage.
`.github/workflows/nightly.yml` runs them daily and on request, the fresh
seeds in two parallel jobs and the fuzzers in a third, and no pull request
runs them (ADR-2026-11-08-2116). Pull requests run fixed seeds, so a
local run of `koan-random` gives CI's result. In monk,
[#15](https://github.com/pmatos/monk/issues/15) brought back the nightly
workflow, and [#16](https://github.com/pmatos/monk/issues/16) brought back its
fuzzing, by AFL++ in QEMU mode in place of cargo-fuzz, which the human ruled
on 2026-11-30 (#1).

## Changes to what judges the proofs

Mergify queues a ready pull request by itself only when it touches none of the
files that judge the proofs or set the checks around them: the Lean axiom check
and its tests, the headline pins, `lean/KoanCheck.lean`, `lean/lakefile.lean`,
`lean/lean-toolchain`, the fingerprint code, `scripts/build-spec.sh`,
`scripts/check-lean-kernel.sh`, `.github/`, `.pre-commit-config.yaml`,
`.mergify.yml`, `AGENTS.md`, `docs/proof-trust.md`, the ADRs of the Lean check
and of this gate, and `docs/decisions/spec-site-lean-build.md`. The condition in
`.mergify.yml` names the exact paths (ADR-2026-12-05-0931). The human queues
such a pull request by hand. An agent never queues or merges one, and edits
these files only when its ticket names them. The human ruled this on
2026-12-05, as the gate to use while every agent opens pull requests as
`pmatos`. Rejected: CODEOWNERS with a required review, since an author cannot
approve their own pull request.

## Preparing and coordinating pull requests

The human ruled on 2026-12-11 in [#330](https://github.com/pmatos/monk/issues/330).
Agents review locally before the first push and include the review fixes in
the first commit. Review depth follows risk. For Lean changes, review the
statements, spec text and tests closely. Lean checks the proofs against the
stated hypotheses. Reviewing after the first push delayed fixes and added CI
runs.

Use one PR per stage of an issue. Intermediate PRs reference the issue by
number. The PR that completes the issue uses `Closes #N`. Sequence PRs that
edit the same generated Lean import lists, spec fingerprints or proof
ledger. Splitting one stage into smaller, overlapping PRs led to repeated
conflicts in those files.

Orchestrators report merges, failures, blockers, questions that need a human
ruling and the rulings themselves as they arise. Hourly reporting often
repeated the same status.

## Pull requests that conflict with main

Mergify does not queue a ready pull request that conflicts with `main`, and
says nothing about it until the pull request has been in the queue. So
`.github/workflows/conflicts.yml` runs on every push to `main`, when a pull
request is marked ready, and by hand. It asks GitHub whether each open ready
pull request to `main` conflicts with it, and asks again every 10 seconds for
up to 2 minutes while GitHub works that out. One that conflicts gets the label
`conflicts-with-main` and one comment, which wakes the agent following it.
That agent merges `main` in, as
[process.md](process.md#how-a-change-reaches-main) says. When the conflict is
gone, the workflow removes the label, so a later conflict gets a new comment.
The workflow reads pull requests through the API and never checks out their
code, so it alone holds write access to labels and comments.

Before it, ready pull requests sat unqueued for three to five hours with no
sign of why (#254, #259, #285). The human ruled this on 2026-12-09. Rejected:
a comment from a Mergify `pull_request_rules` rule, since Mergify marks that
action as being phased out.

## The smoke test before a push

Before a push, an agent runs a smoke test, not every hook
(ADR-2026-11-05-1408). On 2026-11-12, in pmatos/funk#346, while a pull request waited on a
long local `pre-commit run --all-files`, the human asked: "If CI already runs
this, does it matter?" They then ruled: "Maybe locally we should just run a
smoke test to catch the most obvious issues and then let CI do what its meant
to do."

The human ruled on 2026-12-11 in [#330](https://github.com/pmatos/monk/issues/330)
that automatic local commits run the fast hooks. PR CI and Mergify run the full
suites. The slow hooks in the Lean, Mojo and cross-language suites use
`stages: [manual]`. Their CI steps run them over all files behind
the `pre-commit` gate. To run one locally, use
`pre-commit run ID --all-files --hook-stage manual`.

The config defaults to `[pre-commit, commit-msg, pre-push]`. The commit hooks
run the fast checks on staged files. The commit-message hooks check the message
for Conventional Commits, hidden characters and private keys. The smoke test
before a push, `pre-commit run --all-files --hook-stage pre-push`, runs every
hook of the `static` job and `mojo-format`. It needs `pre-commit` and uv, which
installs the pinned Mojo for `mojo-format`. On x86-64 Linux, the native
harness unit tests also need GCC, GNU binutils and glibc development files.

Running slow suites at every local commit repeated work already done in CI
and in the queue. With the new stages, a developer who leaves those suites to
CI first sees a slow-suite failure after pushing. The rules against
`--no-verify` and `SKIP=` apply to all checks.

Rejected: a full `pre-commit run --all-files` before every push. It took 20
minutes or more in funk, for the Rust tests, the Lean suite, the harness and the spec
build, and CI runs them again on every push. Rejected: a script that lists the
smoke hooks' ids. The list would live apart from `.pre-commit-config.yaml` and
drift from it, where a hook's stage sits beside the hook.

## Counts

When `GITHUB_STEP_SUMMARY` is set, as in CI, the test scripts write their counts
to the job summary through `scripts/suite_summary.py` (ADR-2026-11-05-1408).
They also print the counts to the log. Without the variable, the scripts run as
before. The hooks that report this way, and what they count:

- `mojo-test`: test files (one per summary line of Mojo's `TestSuite`), tests
  run, passed, failed and skipped.
- `koan-ref-test`: for each Lean library, the `#guard`, `#guard_msgs`, `theorem`
  and `example` commands that building `lean/` checked, counted in the sources
  without comments and literals; the canonical texts reprinted, the
  non-canonical texts printed as their canonical sibling, and the texts that
  `koan-ref validate` accepts.
- `koan-round-trip`: the texts that monk printed,
  from `tests/koan/` and from the generator, each reprinted and accepted.
- `koan-harness`: the harness's checks, passed,
  failed and invalid, and its check on the invalid-verdict fixture.
- `ci-hooks`: the hooks of each job.

### The Python test runner

Python test hooks report through one runner, `scripts/run_unittests.py`. The
human chose it on 2026-11-05, in pmatos/funk#150: one shared runner that the hooks'
entries call, with no change to any test file. Its arguments are
`HOOK ARGS...`, where `ARGS` are the arguments the hook's entry gave `python`:
a test file, or `-m unittest` and its arguments. Each such entry puts
`scripts/run_unittests.py HOOK` after `python` and keeps the rest.

The tests run in the runner's own process, with what `python` would have given
them: `sys.argv`, `sys.path[0]` and the `__main__` module. The runner exits with
the status their `unittest.main()` chose. When a test file does not import or
does not exist, it exits with 1 or 2, as `python FILE` does. It changes nothing
that the tests print.

When `GITHUB_STEP_SUMMARY` is set, the runner removes it while the tests run, so
nothing they run writes to the summary. It then writes one row, titled "Python
tests (HOOK)": tests run, passed, failed, errors and skipped, expected failures
and unexpected successes when there are any, and the exit status when it is
not 0. When the tests do not run at all, the row says why. It prints the same
line to the log. So a test that needs the variable has to set it itself.

A new Python test hook calls the runner the same way, so that its counts reach
the summary, and also runs when `scripts/run_unittests.py` changes. The
runner's own tests, `scripts/test_run_unittests.py`, run each kind of test
module both the old way and through the runner, and compare the exit status,
the output and what the tests see. They are the hook `run-unittests-test`, in
the `static` job.

Rejected: each test file writes its own counts. Every test file would repeat
the same code, and the human ruled out test changes. Rejected: steps in
`ci.yml` that read the log. Logic would leave `.pre-commit-config.yaml`, which
keeps local and CI one list of checks. Rejected: running the old entry in a
child process and reading its `Ran N tests` line, which holds no count of the
tests that passed.

## Caches

Each job that has hooks with environments caches `~/.cache/pre-commit` under its
own key, since it installs only its own hooks' (ADR-2026-11-05-1408). The `mojo`
job has no cache step.

`pages.yml` copies the `lean` job's Lean setup steps. The copy is four steps,
without the save. Comments say to change both together. The `lean-test`,
`cross`, `harness` and `random` jobs run the same steps by their YAML anchors,
so they need no copy.

### Lean builds

On a pull request, the `lean` job restores `lean/.lake/build` and
`docs/spec/.lake/build` as `main` last built them, and Lake rebuilds what
changed (ADR-2026-11-12-1430). A push to `main` restores neither and builds
both packages from scratch, so every merge is checked from scratch. The human
approved this performance ticket on 2026-11-09, in pmatos/funk#275.

- One entry holds both directories. Only the `lean` job saves it, only on
  `main` and only when every hook of the job passed. Its key is
  `lean-build-<os>-<hash>-<commit>`, where the hash covers `lean/lean-toolchain`,
  `lean/lake*` and `docs/spec/lake*`.
- The restore step's key and restore key are both `lean-build-<os>-<hash>-`, so
  a pull request gets the newest entry of `main` with the same toolchain and
  lakefiles, and a change to either builds from scratch. On `main` the step
  only looks the key up, with `lookup-only`, and the save step reuses its key.
- A pull request never saves: GitHub scopes its entries to it, and they would
  fill the cache. `pages.yml` deploys and builds from scratch.

A hit trusts Lake's traces. A module whose source, imports, toolchain, options
and declared inputs are unchanged keeps `main`'s result, so its `#guard`s and
theorems do not run again; `--wfail` still fails on its replayed warnings. Lake
sees no other read at elaboration, so each one is declared: the `.cases` files
and `citation-cases.json` as `input_file`s, `lean/Koan` for `{includeLiterate}`
as an `input_dir`, the literate JSON that `{includeReadable}` reads as
`@koan/Koan:literate` in `needs`, and the list of `lean/`'s `.lean` files that
`#check_axioms` walks as the target `sourcePaths`
([spec-site-lean-build.md](spec-site-lean-build.md#what-lean-code-in-lean-may-not-do)).
Code that adds a read at elaboration, of a file, a directory, the environment
or the clock, declares it in the same PR. `koanspec` reads the ADRs and
`KOANSPEC_COMMIT` when it renders, which runs on every build.

Measured on 2026-11-12 on a 4-core machine, where clean builds of `lean/` and
of `docs/spec/` with Verso took about 14 minutes each: both build
directories restored onto a fresh checkout make each `lake build` a no-op in
about 1 s, and rendering the document still takes 2 minutes. Editing
`KoanTest.PrintParse` rebuilds only it, and a stray `.lean` file reruns only
`KoanCheck`. An entry is about 1.5 GB on disk and 210 MB compressed. GitHub
evicts the least recently used entries past 10 GB, and every run restores the
toolchain and Verso entry, so older `lean-build-` entries go first.

Rejected: no cache, which rebuilt both packages on every run, also when a pull
request touched neither. Rejected: one entry per package, which doubles the
entries and the steps. Rejected: tracing the file list for all of `KoanTest`,
which would rebuild every test module when a file is added.

### Installer downloads

CI caches its installer download, `elan.tar.gz`. funk's CI also cached
`rustup-init`, which monk does not need. The human asked on 2026-11-05, in
pmatos/funk#160, for the installer downloads to be cached, so that a run
downloads it only on a cache miss. Each cache holds only the downloaded file in
`RUNNER_TEMP`. The key is `<tool>-installer-<os>-<version>-<sha256>`, so a bump
of a pin is a miss.

The pins stay in the workflow, twice in each copy. They are in the `env` of the
step `Restore the <tool> installer`, for the key, and of the step
`Install <tool>` right after it. A bump edits both.

Rejected: the pins in the job's `env`, read by both steps. Every later step of
the job, the toolchain installs and the hooks included, would see them.

`scripts/ci-install.sh elan` runs the install step. It downloads
the installer only when the restore step found no copy, with retries. It checks
the file against its SHA-256 on every run, hit or miss, before using it. A
cached file that fails fails the step on every run. That lasts until a bump
changes the key or the cache entry is deleted. The script also keeps `ci.yml`
within its budget and holds one copy of each download command.

Rejected: the download kept inline in each step. `ci.yml` would pass 20,000
bytes.

One job saves the cache: `lean`, which already saves the Lean toolchain.
`pages.yml` only restores, with `actions/cache/restore`. A save step
runs only on a miss and only when its install step passed. So the cache holds
only a file that passed its check. One saver per key means that two jobs of one
run never race to save it. `pages.yml` deploys, so it never saves a cache.

Rejected: `actions/cache` in every job, restoring and saving at the end of the
job. The jobs that share a key would race to save it, and `pages.yml` would
save.

A warm run downloads no installer. A run after a bump, or the first on a pull
request when `main` has no cache yet, downloads it. The toolchain installs,
uv's install of Mojo, `apt-get`, `uvx` and Lake's fetches are not cached this
way.
