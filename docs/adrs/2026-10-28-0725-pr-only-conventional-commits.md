# Every change reaches main as a squash-merged PR with a Conventional Commit title, through a Mergify queue

Status: accepted
Tier: direction; area: process

## Decision

- A repository ruleset on `main`, versioned in `.github/rulesets/main.json`,
  requires a pull request, blocks force pushes and deletion, requires linear
  history and requires the `pre-commit` and `PR title` checks to pass. Its
  "Restrict updates" rule lets only its one bypass actor, the Mergify app,
  update `main`, in `exempt` mode: nobody else, admins included, pushes or
  merges to `main` directly. In an
  emergency the human edits the ruleset in GitHub settings, then restores it
  from the file.
- Every pull request merges through the Mergify merge queue, configured in
  `.mergify.yml`. Agents open each pull request as a draft and mark it ready
  after its review. Mergify queues every ready pull request to `main` by
  itself, and it enters the queue when its own `pre-commit` and `PR title`
  checks pass. The queue tests up to five queued pull requests
  together on top of the latest `main`, in a draft pull request, and squash
  merges each of them only when `pre-commit` passes there. A failed batch is
  split to find the pull request that broke it.
- The ruleset sets `strict_required_status_checks_policy` to `false`, so a
  pull request need not contain the head of `main`: the queue checks the
  combination instead. A pull request that conflicts with `main` still merges
  `main` into its branch.
- The live ruleset follows the file. It was created with
  `gh api -X POST repos/pmatos/monk/rulesets --input .github/rulesets/main.json`.
  An edit is applied with
  `gh api -X PUT repos/pmatos/monk/rulesets/<id> --input .github/rulesets/main.json`
  and read back: each field the file sets must have the file's value.
- PRs merge by squash only. The commit on `main` is `<PR title> (#N)` with an
  empty body, and the branch is deleted on merge.
- Commit messages and PR titles are Conventional Commits. One checker,
  `conventional-pre-commit`, runs as the local `commit-msg` hook and, in CI,
  against the PR title, through the same `.pre-commit-config.yaml`. The
  PR-title workflow uses `pull_request`, not `pull_request_target`; it needs
  no secrets. Dependabot's commit prefix is `ci`.

The human set the PR rules on 2026-10-28 in pmatos/funk#2. On 2026-12-04 the
human installed Mergify and dropped the up-to-date rule that they had ruled on
2026-11-03 in pmatos/funk#121
([#44](https://github.com/pmatos/monk/issues/44#issuecomment-7413610102)).

## Why

Many agents commit to monk at once. Every change must be reviewable and gated
by CI, history on `main` must stay linear and readable, and commit messages
must be machine-readable. Checks that ran on an older `main` no longer
describe what a merge produces: two pull requests that each pass alone can
break `main` together. The queue runs the checks on what the merge produces.
With a 40-minute CI run, requiring each pull request to be up to date let only
one pull request merge per run, while a batch merges up to five. pmatos/funk#108 and pmatos/funk#110 were open at once with ADRs for the same
minute.

## Rejected alternatives

- **The up-to-date policy, merging one pull request at a time.** Each merge
  left every other pull request behind, so about one merged per CI run.
- **GitHub's merge queue.** GitHub offers one only to repositories that an
  organization owns, and a user owns `pmatos/monk`.
- **A serial Mergify queue, one pull request per run.** It saves the manual
  updates but merges no faster.
- **Up-to-date policy off, relying on CI on `main`.** A clash is found only
  after it lands, and every later pull request fails until `main` is fixed.
- **Also lint commits pushed to `main`.** Every commit on `main` is a squash
  whose header is the PR title, which is already checked.
- **commitlint.** Stricter, but a second implementation in Node that could
  disagree with the local hook.
