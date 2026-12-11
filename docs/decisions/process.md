# Current decisions: process

This page says what holds today for how monk is built and changed. It is the
record: when this page and an ADR it cites disagree, the page wins, and the ADR
is fixed or deleted (ADR-2026-11-09-1610). [process-ci.md](process-ci.md)
continues it with CI, checks and PR coordination.

## Who decides what

Every agent follows one approval boundary, orchestrators included
(ADR-2026-11-06-0744).

- An unanswered direction question waits in a `human-ready` issue. A timeout or
  the human's absence never supplies an answer. Independent work continues.
- Ambition means finishing the agreed ticket scope. Additional work is filed
  separately. The human rules before a ticket widens.
- An agent asks before starting a new performance or scale ticket.
- An agent asks before introducing new tooling or checking machinery. That
  includes hooks and verifiers.

Routine implementation choices, such as naming and test details, may proceed
within the ticket's scope. They must be recorded. Existing authorized checks can
proceed. Recording a direction choice afterward does not authorize it.
`AGENTS.md` holds these standing rules. The human approved the three rules as
written on 2026-11-06, in pmatos/funk#171.

Rejected: deciding a direction question and recording the choice afterward. The
M0 close-out audit found agents doing so while the human was away, widening
tickets and starting work against the human's ordering.

## The order of the milestones

M1 is "Complete the koan IR". koan is complete before the full backend starts
(ADR-2026-11-05-2255). Every backend, pass and frontend is built against the IR.
A late change to it costs the most. M1 takes koan to an IR that the frontends can
lower their sequential code to. Concurrency, exceptions and contracts arrive
through hooks M1 leaves in the format (ADR-2026-11-09-1548). The human ruled on
2026-11-05 that the IR is complete before the full backend: "Getting the IR
right is one of the most important parts of this project."

Rejected: growing the IR inside the backend milestone. The old roadmap put
memory and effect classes at step 2 of six in the backend milestone, so the
register allocator would have been built before koan had loads and stores.

M1's scope is in `docs/roadmap.md`. The M0 close-out audit issues come first.
Then come these items:

- memory (S3);
- effect classes (H7);
- globals and external functions (H3);
- floating point (S5);
- aggregates;
- dialects and extensions (H4, H5), with a second dialect in tree.

M1 also gives the frontends what their sequential code needs
(ADR-2026-11-09-1548):

- indirect calls and function addresses;
- calls to variadic external functions;
- stack allocation;
- volatile accesses;
- `unreachable`;
- proper tail calls;
- memory intrinsics;
- inline assembly.

Each item goes through every layer at once. That includes a naive backend
lowering, so that the harness checks the item natively. Native lowering of inline
assembly waits for M4 (ADR-2026-11-09-1552). The second dialect has no lowering
to core and no native backend in M1 (ADR-2026-11-09-1545).
semantics-m1-design.md has these designs.

These stay out of M1, with a hook in the format (ADR-2026-11-09-1548):

- Defining variadic functions. The signature syntax admits them, and the verifier
  rejects a definition until the C frontend (M4) needs one.
- Concurrency (S6). The hook is the `ordering` attribute on memory ops.
- Exceptions and unwinding. A dialect may add terminators with extra successors,
  such as a call with an unwind successor.

Contract ops are also out of M1. They come as Vow's own dialect in M3
(ADR-2026-11-09-1548). C code that defines variadic functions, uses atomics or
throws cannot be lowered until M4 or later. The human ruled this split on
2026-11-09, in pmatos/funk#201.

Rejected: keeping M1's old goal, an IR that "real programs and the frontends"
can lower to. pmatos/funk#201 found that M1's scope did not deliver it.

Vectors and structured control flow (H6) stay with the milestones that need them.
S8 is M9, which runs after M2. M2's optimizer passes land checked by tests only.
The human ruled both on 2026-11-12, in #90 (ADR-2026-11-05-2255).

The later milestones are:

- M2, full x86-64 backend;
- M3, Vow frontend;
- M4, C and C++ frontend;
- M5, compile the Linux kernel;
- M6, JIT compilation;
- M7, x86 to arm64 binary translation;
- M8, WebAssembly backend, for wasm32 and wasm64, tested with wasmtime
  (ADR-2026-11-11-1450). Its number does not set the order of work.
- M9, per-compile refinement checks (S8), after M2.

Accepted ADRs, spike reports, issues and comments older than this numbering keep
their wording. In them, M1 to M6 mean today's M2 to M7. Living docs use the new
numbers: `docs/roadmap.md`, `README.md` and the spec's prose.

Issue #44 is the M1 epic, and the audit issues block it. Issue #43 is the M2
epic, and #44 blocks it. The GitHub milestones follow the numbers.

M8's epic is #65. The human ruled on 2026-11-11, in #64 and #65, that the
WebAssembly backend is a new milestone. It targets the most recent WebAssembly
version with its accepted proposals. Host references such as `externref` are
target extension types, as LLVM's `TargetExtType`. wasmtime is approved as new
tooling for its tests. The human approved the roadmap change, PR pmatos/funk#304. The
deferred decisions moved to `docs/roadmap-deferred.md` then, to keep the
roadmap within the file budget. Rejected: host references as a kind of
`ptr<N>`. A host reference is not a pointer into a koan memory and cannot be
stored in one.

## The public API

P2, the shape of monk's public API, is decided at the start of M3, before Vow
frontend work begins. It is a `human-ready` issue on M3's epic. Until then the
Mojo API may change freely, and M1 and M2 do not design for API stability
(ADR-2026-11-09-1554). The human ruled this on 2026-11-09, in pmatos/funk#204. M3's Vow
frontend is the first user that builds on monk, so the first real user shapes
the API.

Rejected: deciding P2 in M1, with the IR contract. M1 settles the text format
and the spec; the Mojo API is a separate contract, and no user builds on it yet.

## How a change reaches main

Every change reaches `main` as a squash-merged pull request
(ADR-2026-10-28-0725). Two repository rulesets enforce this, versioned in
`.github/rulesets/`. The human set the first rules on 2026-10-28, in
pmatos/funk#2.

`main.json` requires a pull request, linear history, squash merges and the
`pre-commit` and `PR title` checks. It blocks force pushes and deletion. It has
no bypass actors, so it binds Mergify too. `main-updates.json` holds only the
"Restrict updates" rule, with the Mergify app as its one bypass actor. So only
Mergify updates `main`, and nobody else, admins included, pushes or merges to it.
A bypass skips the whole ruleset it belongs to, so the update rule has a ruleset
of its own. The human ruled the split on 2026-12-04. In an emergency the human
edits a ruleset in GitHub settings, then restores it from its file.

Every pull request merges through the Mergify merge queue, configured in
`.mergify.yml`. On 2026-12-04 the human installed Mergify and dropped the rule
that a pull request is up to date with `main`
([#44](https://github.com/pmatos/monk/issues/44#issuecomment-7413610102)):
`main.json` sets `strict_required_status_checks_policy` to `false`.

Agents open each pull request as a draft, and mark it ready (`gh pr ready`) once
it is reviewed. Mergify queues every ready pull request to `main` that `pmatos`
opened by itself, through Merge Protections' `auto_merge_conditions`, unless it
changes a proof judge
([process-ci.md](process-ci.md#changes-to-what-judges-the-proofs)). Agents
open pull requests as `pmatos`. Any other, such as Dependabot's or a fork's, is
queued by hand with `mergify queue add` once its reviewed commit is its head. A
push takes it out of the queue for good. The human ruled this on 2026-12-04
too. A pull request that waits on another stays a draft. A pull request enters
the queue when its `pre-commit` and `PR title` checks pass.

The queue tests up to five queued pull requests together on top of the latest
`main`, in a draft pull request. When `pre-commit` passes there, it squash merges
each of them. A failed batch is split to find the pull request that broke it. So
two pull requests still cannot break `main` together.

A ready pull request re-enters the queue after every push. So before pushing
work that needs review, an agent runs `gh pr ready --undo`, and marks it ready
again after the review. A pull request that conflicts with `main` merges `main`
into its branch. The fix may stay ready only if it keeps existing sides and
writes no new code. The human ruled this on 2026-12-04.

Rejected: the up-to-date rule with one merge at a time. Each merge left every
other pull request behind, so with a 40-minute CI run about one merged per run.
Rejected: GitHub's merge queue, offered only to repositories that an
organization owns. Rejected: leaving the policy off and relying on CI on
`main`. A clash is found only after it lands.

Each live ruleset follows its file: `main` is ruleset 28378860 and
`main-updates` is 28758287. An edit is applied with
`gh api -X PUT repos/pmatos/monk/rulesets/<id> --input <file>` and read back
with `gh api repos/pmatos/monk/rulesets/<id>`. Each field the file sets must
have the file's value. A live ruleset also holds fields its file does not set.

The commit on `main` is `<PR title> (#N)` with an empty body. The branch is
deleted on merge.

Commit messages and PR titles are Conventional Commits. One checker,
`conventional-pre-commit`, covers both, through the same
`.pre-commit-config.yaml`. It runs as the local `commit-msg` hook, and in CI
against the PR title. In CI it stays in `pr-title.yml` (ADR-2026-11-05-1408).
That workflow uses `pull_request`, not `pull_request_target`, because it needs
no secrets. Dependabot's commit prefix is `ci`, so its PR titles are
conventional.

Rejected: commitlint. It is stricter, but a second implementation in Node that
could disagree with the local hook. Rejected: also linting commits pushed to
`main`. Every commit on `main` is a squash whose header is the PR title, which
is already checked.

## File size

Every text file in the repository is at most 20,000 bytes
(ADR-2026-10-28-0724). That is about 5k tokens of prose, or 5-7k tokens of code.
An agent works best on a file it can read whole. The human set this rule on
2026-10-28, in pmatos/funk#2, which adopted it from jsse.

The `file-size-budget` hook, `scripts/check_file_size.py`, enforces the cap. On
commit, pre-commit passes it the staged text files and skips binaries. CI runs
it over every file (ADR-2026-11-05-1408).

The cap is strict for every file, with no ratchet. Only generated or vendored
files are exempt, through the hook's `exclude` pattern. Authored code is never
exempt. `docs/adrs/INDEX.md` is generated, and the hook excludes it
(ADR-2026-11-09-1610).

Modules are split by responsibility from the start. When the hook fails, it
names each file and its size and says how to split.

Rejected: counting real tokens. Claude's tokenizer is not available offline,
and proxies download data inside a commit hook. Bytes are deterministic,
instant and language-neutral. Rejected: porting jsse's checker, with its
ratchet and diff-based CI mode. pre-commit already gives staged content, file
selection and binary detection.

## CI and its checks

Every check is a hook of `.pre-commit-config.yaml`, and CI runs each suite of
hooks as its own job behind one gate job, `pre-commit` (ADR-2026-11-05-1408).
[process-ci.md](process-ci.md) says what each job holds, the smoke test an
agent runs before a push, how the suites report their counts, and what CI
caches.

## ADRs

### The pages are the record

The pages of `docs/decisions/` are the record of what holds
(ADR-2026-11-09-1610). The human ruled this on 2026-11-11 in pmatos/funk#307: "This is
git - if we delete a file it's never lost." When a page and an ADR disagree,
the page wins, and the ADR is fixed or deleted. Rejected: pages that only
summarize immutable ADRs, which grew chains of refining ADRs that no one reads.

- Each direction rule on a page keeps one line on the main rejected
  alternative and why, so that no agent proposes it again.
- A rule that the human ruled says so, with the date, also when the ADR that
  recorded the ruling is deleted or folded into another.
- A PR that adds or changes a direction ADR updates its area page in the same
  PR.

There is one page per area, citing the ADRs it rests on. A page that outgrows
the file-size budget continues in a sibling, `AREA-TOPIC.md`.

### What an ADR is

An ADR is only a direction decision that binds more than one module, or a
future dialect or target (ADR-2026-11-09-1610). Its form is Decision, Why and
Rejected alternatives, in about 300 words. These go in the module's doc comment
or on the area page instead:

- a proof's internal structure;
- an external standard the code already follows, such as an ABI or IEEE 754;
- a choice that the next PR of the same ticket may revise;
- implementation detail that only one module needs.

An ADR is edited in place when its decision changes, since git keeps the
history. There are no refining ADRs and no `superseded` status. Rejected: a new
ADR for each change, which made same-day write-then-supersede pairs. pmatos/funk#307
folded each chain of `refined by` and `extended by` links into one ADR or,
where the linked ADRs were separate decisions, removed the link. So a status
is `accepted` alone, and an ADR that builds on another cites it in its text.

CI warns, and never fails, when a pull request adds more than two ADRs. The
step `Warn when a pull request adds more than two ADRs` of the `static` job
runs `scripts/check_adr_ids.py --warn-added` on a pull request. It counts the
ADR ids at HEAD, the merge, that HEAD^1, its base, does not have, so the job
checks out two commits. It prints a GitHub `::warning::` and exits with 0. It is
a step, not a hook, because `pre-commit run --all-files` has no base to count
from. It is the one exception to "every check is a hook": it never fails, and
the human asked for it in pmatos/funk#307. Do not move it into a hook.

### Tier, area, index and removed ADRs

Every ADR ends its status paragraph with one line, `Tier: TIER; area: AREA`
(ADR-2026-11-09-1610). The tier follows one test:

- `direction` says what koan is, or sets a rule that every change follows. A
  change to another module or tool would be bound by it.
- `implementation` says how one tool does one thing.

The area is one of nine: `semantics`, `text-format`, `validation`, `koan-ref`,
`rust-ir-and-tools`, `x86-64-backend`, `testing-and-harness`, `spec-site` and
`process`. An ADR that spans areas sits where a reader would look for it. The
human ruled on 2026-11-09, in pmatos/funk#170, for tiers, a generated index, a rule for
when not to write an ADR, and one page per area.

`scripts/adr_index.py --write` generates `docs/adrs/INDEX.md`. It has one line
per ADR: tier, area, title and what holds now, which is the ADR itself, since
ADRs are edited in place and no status names another. It links each ADR to its
page. A status that does not start with `accepted` fails.

A deleted ADR gets a row in the table of its area,
`docs/adrs/removed/AREA.json`: its file, where its rule lives now, and the last
commit on `main` that changed the file. One table per area keeps each under the
file-size budget. Where the rule lives is an ADR, or a page section,
`docs/decisions/PAGE.md#ANCHOR`. The index ends with these rows as its Removed
table, each linking the old file at that commit.

The `adr-index` hook fails when the index is stale or an ADR has no tier and
area. It also fails when no page of an ADR's own area cites it, and when a row
of a removed table names an ADR, page or heading that does not exist.

### ADR ids

An ADR is named `YYYY-MM-DD-HHMM-slug.md`, with the UTC time it was written
(ADR-2026-10-30-1329). When an ADR already holds that minute, the newer one adds
the seconds: `YYYY-MM-DD-HHMMSS-slug.md`. An ADR's id is its whole timestamp, so
the minute form and the seconds form are two ids. The human ruled this naming
rule on 2026-10-30, in pmatos/funk#38, after pmatos/funk#34 and pmatos/funk#35 both named an ADR for 2026-10-30
10:31.

Rejected: sequence numbers. Concurrent pull requests collide on "the next
number" far more often than on a minute, and renumbering breaks citations.
Rejected: seconds on every new ADR, or renaming to the next free minute. The
first makes names differ for no reason in the common case, and the second
loses the time the ADR was written.

The `adr-ids` hook, `scripts/check_adr_ids.py`, fails on a name that does not
have one of the two forms. It needs ASCII digits, a real date and time, and a
slug of lower-case words joined by hyphens. It also fails when two files share
an id, and names every file with that id. And it fails when an ADR takes the
id of a row of a removed table, since a removed id is never used again.

The hook does not take pre-commit's file list. So a commit that adds one ADR is
still checked against the ADRs already on `main`. It reads git's index, not the
directory, so untracked files do not fail a commit. It cannot tell which ADR is
newer, so it accepts either form. Review keeps the seconds form for a taken
minute. `adr-ids-test` runs the hook's tests in `scripts/test_check_adr_ids.py`.

Two pull requests cannot merge a clash. The queue tests the second one together
with the first on `main`, so it fails `adr-ids` there before it merges
(ADR-2026-10-28-0725).

A minute-form id is a prefix of a seconds-form id of the same minute. A search
for a citation must stop at the end of the digits.

### ADR citations

The `adr-citations` hook, `scripts/check_adr_citations.py`, checks ADR citations
in every tracked text file (ADR-2026-11-05-1709). A text file here is UTF-8,
holds no NUL byte and is not a symbolic link. The hook runs on every commit.
Deleting or renaming an ADR breaks citations in files the commit does not touch.
CI runs it with `--all-files`. The human decided this on 2026-11-05, in pmatos/funk#44:
a fast Python hook with the Lean checker's grammar, a list of fixtures, its own
test hook and test cases that both checkers share.

Rejected: the Lean checker for every file. A commit would wait for Lean and
Verso to build, which takes minutes in a fresh clone.

The hook ports the grammar of the spec checker, which is
`docs/spec/KoanSpecSite/Citation.lean`. The spec build still checks citations in
its own sources
([spec-site.md](spec-site.md#the-adr-appendix-and-its-citations)).

A citation of a removed ADR fails, and the message names where its rule lives
now, from the removed tables. The spec build reads the same tables and fails
the same way. A citation ends at its last digit, so it matches a whole id. Four or six digits
after the date are an id, and any other number is malformed. A placeholder is
not a citation. Code spans and fenced code blocks are blanked first, because
code is quoted, not cited. The grammar does not read the date. A citation names
an ADR only when a tracked ADR's file name starts with its id, and `adr-ids`
accepts only real dates and times, so a citation of an impossible date or time
names no ADR in both checkers.

`docs/spec/KoanSpecSite/citation-cases.json` is one table of cases. The spec's
tests and the hook's tests both read it. A change to either grammar adds a case
there, which both must pass. Rejected: a test suite of its own for each
checker. Nothing would notice when the grammars part.

`FIXTURES` in the script lists, each with a reason, the files whose bad citations
are test data on purpose. Those files are not checked. A listed file that git
does not track, or that cites no missing ADR, fails the hook. `adr-citations-test`
runs the hook's tests. Both hooks have a step in the `static` job.
