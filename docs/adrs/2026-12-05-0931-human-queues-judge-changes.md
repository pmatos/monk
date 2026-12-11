# A pull request that changes what judges the proofs is queued only by the human

Status: accepted
Tier: direction; area: process

## Decision

- `.mergify.yml` queues a ready pull request by itself only when it touches
  none of these: the Lean axiom check and its tests
  (`lean/KoanTest/Axioms*.lean`), the headline pins and their command
  (`lean/KoanTest/Headline*.lean`), `lean/KoanCheck.lean`,
  `lean/lakefile.lean`, `lean/lean-toolchain`, the fingerprint code
  (`docs/spec/KoanSpecSite/Fingerprint.lean`), `scripts/build-spec.sh`,
  `scripts/check-lean-kernel.sh`, everything under `.github/`,
  `.pre-commit-config.yaml`, `.mergify.yml`, `AGENTS.md`,
  `docs/proof-trust.md`, ADR-2026-10-30-1452, this ADR,
  ADR-2026-12-05-0930 and `docs/decisions/spec-site-lean-build.md`.
- The human queues such a pull request by hand. An agent never queues or
  merges one, by `mergify queue`, `gh pr merge` or any other way, and never
  edits one of these files unless its ticket names it.
- The human ruled this on 2026-12-05, as the gate to use until agents open
  pull requests under an identity of their own.

## Why

The checks that judge a proof live in the repository they judge. With no
required approval, a pull request could weaken the axiom check, the
`--wfail` build, a pin or CI, and merge on its own green run. Every agent
opens its pull requests as `pmatos`, so GitHub's required review from a code
owner cannot tell the human from an agent: an author cannot approve their own
pull request. A condition on the files is the gate that works today.

## Rejected alternatives

- **CODEOWNERS with a required review.** It needs agents to open pull
  requests under another identity first; the human may move to it later.
- **A label that allows the merge.** Any agent can add a label.
- **Gating every fingerprint change.** About one pull request in five bumps
  one, so the human would queue most spec work by hand.
