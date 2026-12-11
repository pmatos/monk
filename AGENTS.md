# Monk

Monk is a compiler toolchain. GitHub repo: **`pmatos/monk`**. Use this
owner/repo for every `gh` and GitHub MCP call.

## The port to Mojo

Monk is funk ported to Mojo, and [#1](https://github.com/pmatos/monk/issues/1)
tracks the port. The human ruled on 2026-11-30 that funk is frozen at the tag
`funk-frozen` of pmatos/funk, that its Rust code is ported to Mojo, and that
the IR is named koan. monk's code is Mojo: the packages `monk_ir`, `monk_x86_64`, `monk_sys` and
`monk` in `src/`, with the entry point `src/main.mojo` and the tests in
`tests/mojo/`. `pyproject.toml` and `uv.lock` pin a Mojo 1.3.0 nightly, run as
`uv run --locked --group mojo mojo`
([docs/decisions/rust-ir-and-tools.md](docs/decisions/rust-ir-and-tools.md)). The Lean in `lean/` and the spec in `docs/spec/` came across verbatim.

The comparison with funk runs locally, not in CI, and monk's code and CI do not
reference funk's repository: the human ruled so on 2026-12-01. A link to a
record of funk's, such as `pmatos/funk#N` or a removed ADR's row, stays.

## How this project is built

A human guides; agents build. The human sets the direction: the spec, the
roadmap, and the calls only they can make. Agents do the rest: design,
implementation, tests, docs, ADRs, reviews and PRs. Leave everything so that
the next agent, starting cold, can continue from the repository alone.

Take a question to the human only when it is a direction call that the spec,
roadmap and ADRs do not settle (label the issue `human-ready`). Within the
agreed ticket scope, how to build, test or split the work is yours to decide
and record.

## Direction questions and standing rules

- An unanswered direction question waits. Record it in a `human-ready` issue.
  Never choose an answer because a timeout expires or the human is
  unavailable. Continue work that does not depend on the answer.
- Routine implementation choices, such as naming and test details, may
  proceed within the ticket's scope and must be recorded.
- Ask the human before starting a new performance or scale ticket, or
  introducing new tooling or checking machinery, including hooks and
  verifiers. Existing authorized checks and routine implementation choices
  can proceed.

These rules apply to every agent, including orchestrators. The human approved
them in pmatos/funk#171; ADR-2026-11-06-0744 records the decision.

## Impossible is nothing

That is our mantra. We are ambitious: we do not shy away from large amounts of
work, and we set out to achieve what looks impossible. In practice:

- Ambition means completing the agreed scope. Finish everything the ticket
  asks for. File additional work separately and obtain the human's ruling
  before widening the ticket.
- Size is never a reason to cut scope. Never call a task "too large", and never
  take "the simple road" when it gives up part of the goal.
- Large work gets a plan, not a smaller target. Break it into issues and a
  sequence of reviewable PRs, then deliver all of them.
- No stubs, placeholder implementations or "out of scope for now" to make work
  look finished. Anything left is tracked in an issue that says what remains.
- A real blocker is a contradiction in the spec, a missing direction call, or
  a technical limit you have evidence for. Name it, with what would unblock
  it. Effort is never a blocker.
- Ambition does not relax rigour: every change still passes every check below.

## Where we are going: spec, roadmap, ADRs

These are our guidelines to where we want to go. Before starting a task, read
the parts relevant to it; make sure the work moves the roadmap forward.

| Document | Path              | Answers                               |
| -------- | ----------------- | ------------------------------------- |
| Spec     | `docs/spec/`      | What monk is and must do              |
| Roadmap  | `docs/roadmap.md` | What we build next, and in what order |
| ADRs     | `docs/adrs/`      | What we decided, and why              |

- The spec and roadmap set direction, so changing them is a direction call:
  propose it in its own PR, say why, and flag it for the human.
- If your work would contradict any of the three, surface the conflict
  explicitly. Never override one silently.
- If one does not exist yet, ask the human for the direction it should give
  rather than inventing it.

## ADRs

Write an ADR in `docs/adrs/` only for a direction decision that binds more than
one module, or a future dialect or target. Its form is Decision, Why and
Rejected alternatives, in about 300 words. A proof's internal structure, an
external standard the code already follows (an ABI, IEEE 754), a choice the
next PR of the same ticket may revise, and detail that only one module needs
go in that module's doc comment or on the area page. CI warns when a PR adds
more than two ADRs. Naming, rules and template:
[`docs/adrs/README.md`](docs/adrs/README.md).

An ADR is edited in place when its decision changes; git keeps the history.
There are no refining ADRs and no `superseded` status. A deleted ADR gets a row
in the table of its area, [`docs/adrs/removed/AREA.json`](docs/adrs/removed/),
and every citation of it is rewritten in the same PR. Each ADR carries a tier
and an area, and [`docs/adrs/INDEX.md`](docs/adrs/INDEX.md) lists them with
what holds now and the removed ones (ADR-2026-11-09-1610).

The area pages in [`docs/decisions/`](docs/decisions/) are the record. An agent
starting cold reads them first: each says what holds today. When a page and an
ADR disagree, the page wins, and the ADR is fixed or deleted. Each direction
rule on a page keeps one line on the main rejected alternative, and a rule the
human ruled says so, with the date. A PR that adds or changes a direction ADR
updates its area page in the same PR.

## Every change goes through a PR

Two rulesets on `main` ([`.github/rulesets/`](.github/rulesets/)) block direct
pushes, force pushes and deletion for everyone, the human included. Only the
Mergify app updates `main`, and the rules bind it too. Every commit reaches `main` as the squash merge of a PR whose required
checks, `pre-commit` and `PR title`, are green.

1. Branch from an up-to-date `main`. Never commit on `main`.
2. Write commit messages as Conventional Commits; the `commit-msg` hook checks.
   Review the diff locally before the first push and include the review fixes
   in the first commit. Match review depth to risk. For Lean work, focus on
   statements, spec text and tests.
3. Open the PR as a draft (`gh pr create --draft`), with a title that is a
   Conventional Commit header: squash merging makes it the commit message on
   `main`. Describe what changed and why. Use `Closes #N` for the PR that
   completes the issue and a plain issue reference for an intermediate stage.
4. A PR need not be up to date with `main`: the Mergify queue tests it with
   the latest `main` before it merges (ADR-2026-10-28-0725). If it conflicts
   with `main`, merge `main` into it. A ready PR that conflicts gets the label
   `conflicts-with-main` and a comment from the `Conflicts` workflow, since
   Mergify will not queue it; merge `main` in then, and the label goes away by
   itself.

   When the merge stops on conflicts, run `python3 scripts/merge_main.py
   resolve`. It resolves conflicts that differ only in spec fingerprints,
   writes the generated files again (the Lean import lists, the coverage
   matrix and, once nothing else conflicts, `docs/adrs/INDEX.md`), and lists
   what is left for you. Never resolve a generated file by hand. After the
   spec builds, `python3 scripts/merge_main.py fingerprints LOG` repins the
   stale fingerprints that its output names; read each listed block again.
   See [docs/decisions/process-generated.md](docs/decisions/process-generated.md).
5. Once the PR is reviewed and CI is green, mark it ready (`gh pr ready <N>`).
   Mergify then queues it by itself and squash merges it. A draft never enters
   the queue, so keep a PR a draft while it waits on another PR. Only Mergify
   can merge to `main`. A ready PR re-enters the queue after every push, so
   run `gh pr ready --undo <N>` before pushing work that needs review. A
   conflict fix may stay ready only if it keeps existing sides and writes no
   new code. For a fix that writes code, make the PR a draft before the push,
   then review it, with a PR comment on what it changed. Queue a PR that
   `pmatos` did not open by hand (`mergify queue add`), only when its head is
   the reviewed commit; a push removes it from the queue for good.

Format: `type(scope)!: summary`. Types: `feat`, `fix`, `perf`, `refactor`,
`docs`, `test`, `build`, `ci`, `chore`, `style`, `revert`. `!` marks a breaking
change. Write the summary in the imperative mood, lower case, no full stop,
and keep the title under 72 characters. Rationale: ADR-2026-10-28-0725.

Use one PR per stage of an issue. Sequence PRs that edit the same generated
Lean import lists, spec fingerprints or proof ledger. Orchestrators report
merges, failures, blockers, direction questions and their rulings as they arise.
See [process-ci.md](docs/decisions/process-ci.md#preparing-and-coordinating-pull-requests).

## Hooks and checks

Run `./scripts/ensure-hooks.sh` before anything else in a clone. Claude's
`SessionStart` hook runs it, and a `PreToolUse` gate blocks edits and shell
commands until it succeeds. Start agents in another worktree with
`./scripts/agent-session.sh --worktree <path> <agent-command> [args...]`.

- Use `pre-commit` and uv for local checks. uv installs the Mojo nightly
  pinned in `pyproject.toml` and `uv.lock`. On x86-64 Linux, the fast native
  harness tests also need `gcc`, GNU binutils (`as`, `ld`, `nm`) and glibc
  development files. A local run of a slow suite uses the same tools as its
  CI job. Lean builds need elan. The Mojo probes and speed check need
  valgrind. The cross suite also needs `make` and `git` with access to
  github.com to build the pinned Berkeley TestFloat sources into `~/.cache`.
- Never bypass checks: no `--no-verify`, no `SKIP=`, no overridden
  `core.hooksPath`. If hooks cannot install or run, report why and do not
  commit until the environment is fixed.
- Before pushing, run the smoke test,
  `pre-commit run --all-files --hook-stage pre-push`. It runs the fast hooks
  on every file in under a minute: formatting, lint, the file-size budget, the
  ADR and citation checks and the Python tests. If a fixer changes a file,
  commit the fix and run the smoke test again.
- Commits and the smoke test run the fast checks. The slow hooks use
  `stages: [manual]`. PR CI and the merge queue run them on all files
  (ADR-2026-11-05-1408). Run an individual slow hook locally when it helps
  with `pre-commit run ID --all-files --hook-stage manual`. A PR merges only
  after its required checks and the queue's checks pass. Only CI can fail
  `mojo-speed` (ADR-2026-11-09-1645).
- Every check lives in `.pre-commit-config.yaml`, which keeps local and CI one
  list. Add new linters and formatters there, not in a workflow, and give each
  new hook a step in one job of `.github/workflows/ci.yml`: the `ci-hooks`
  hook fails until it has one.

## File-size budget

Every text file is at most **20,000 bytes**, about 5–7k tokens of code, so any
agent can read any file whole in one pass. The `file-size-budget` hook enforces
it on commit and in CI. Rationale: ADR-2026-10-28-0724.

When a file would exceed it, split by responsibility: move a cohesive group of
functions, types, tests or doc sections into a focused sibling file or module,
keep a small entry point, and update imports, links and callers. Never minify,
cram or shorten names to fit. Only generated or vendored files may be excluded,
through the hook's `exclude` pattern.

## Unsafe Mojo

Unsafe code is allowed only in `src/monk_sys/libc.mojo`, the one module that
wraps libc. There, `external_call` and a buffer's `unsafe_ptr` are allowed,
and every `external_call` has a comment starting `# Safe:` just above it
that says why the call is safe. The `mojo-unsafe` hook rejects every other
unsafe word in `src/` and `tests/`. Allowing more needs a human ruling and
an edit of ADR-2026-11-03-0808 in place. The `mojo-placeholders` hook rejects
placeholders and debug prints.

## Lean proof trust

The human ruled these on 2026-12-05 ([docs/proof-trust.md](docs/proof-trust.md),
ADR-2026-10-30-1452, ADR-2026-12-05-0930, ADR-2026-12-05-0931). They hold for
every file of `lean/`.

1. Never write `sorry`, `admit`, `axiom`, `unsafe`, `partial`, `opaque`,
   `@[implemented_by]`, `@[extern]` or `set_option debug.skipKernelTC`.
2. Never use `native_decide`, `decide +native` or a `bv_decide` that adds a
   native axiom outside `lean/KoanTest/`. When `decide` is too slow, use
   `decide +kernel`, prove the goal by hand, or prove a general lemma.
3. Never change, remove or re-pin a result in `lean/KoanTest/Headline.lean`.
   If one cannot be proved as stated, stop and open a `human-ready` issue
   with the goal.
4. Never change a statement or a definition in `lean/Koan/` to make a proof
   go through. When your pull request bumps a fingerprint, its body lists
   each changed declaration and the ticket requirement that changed it.
5. Change a `#guard_msgs in #print axioms` pin only to remove an axiom. If a
   theorem gains one, list it in the pull request's body under
   "Trust changes".
6. Pass an unproven assumption as a hypothesis in the statement, never as an
   axiom.
7. Never edit a file that judges the proofs, as `.mergify.yml` lists them,
   unless your ticket names it. Never queue or merge a pull request that
   touches one (`mergify queue`, `gh pr merge`): the human does.
8. When the Lean build fails, fix the proof. Never weaken `--wfail`, the axiom
   check, a pin or a heartbeat limit to `0`.

## Working safely

- Kill processes only by a PID you recorded; never `pkill -9 <pattern>`, since
  patterns have matched the agent's own shell.
- Give long builds and test runs an explicit timeout up front. Never rebuild a
  binary while a test run is using it.
- Clear stale build caches before declaring that a repro still fails.

## Agent skills

- **Issue tracker:** GitHub issues on `pmatos/monk`, via `gh`; external PRs are
  not a triage surface. See [`docs/agents/issue-tracker.md`](docs/agents/issue-tracker.md).
- **Triage labels:** `needs-triage`, `needs-info`, `agent-ready`, `human-ready`,
  `wontfix`. See [`docs/agents/triage-labels.md`](docs/agents/triage-labels.md).
- **Domain docs:** `CONTEXT.md` (glossary, created lazily) and `docs/adrs/`. See
  [`docs/agents/domain.md`](docs/agents/domain.md).
