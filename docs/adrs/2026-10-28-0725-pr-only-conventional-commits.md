# Every change reaches main as a squash-merged PR with a Conventional Commit title, through a Mergify queue

Status: accepted
Tier: direction; area: process

## Decision

- Two rulesets on `main`, versioned in `.github/rulesets/`, enforce this.
  `main.json` requires a pull request, linear history, squash merges and the
  `pre-commit` and `PR title` checks, and blocks force pushes and deletion. It
  has no bypass actors, so it binds Mergify too. `main-updates.json` holds only
  the "Restrict updates" rule, with the Mergify app as its one bypass actor:
  nobody else, admins included, updates `main`. A bypass skips its whole
  ruleset, hence the split. Each live ruleset follows its file, applied with
  `gh api` and read back.
- Every pull request merges through the Mergify merge queue, configured in
  `.mergify.yml`. Agents open each pull request as a draft and mark it ready
  after its review. Mergify queues every ready pull request that `pmatos`
  opened against `main`, once its `pre-commit` and `PR title` checks pass. The
  queue tests up to five queued pull requests together on top of the latest
  `main`, in a draft pull request, and squash merges each of them when
  `pre-commit` passes there. A failed batch is split to find the culprit.
- `strict_required_status_checks_policy` is `false`: a pull request need not
  contain the head of `main`, because the queue checks the combination.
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
- **Up-to-date policy off, relying on CI on `main`.** A clash is found only
  after it lands, and every later pull request fails until `main` is fixed.
- **Also lint commits pushed to `main`.** Every commit on `main` is a squash
  whose header is the PR title, which is already checked.
- **commitlint.** Stricter, but a second implementation in Node that could
  disagree with the local hook.
