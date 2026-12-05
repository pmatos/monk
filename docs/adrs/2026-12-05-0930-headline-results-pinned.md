# The statements of koan's headline results are pinned, and only the human re-pins them

Status: accepted
Tier: direction; area: spec-site

## Decision

- `lean/KoanTest/Headline.lean` lists koan's headline results with
  `#pin_headline`, one name and one pin each. It holds nothing else but its
  imports. The human ruled the first list on 2026-12-05: the round trip of the
  text format, the check that decides validity, the laws of the core and `gpu`
  dialects and of their sum, and the soundness of a run with callbacks.
- A pin is a hash of the declaration's statement, its type, with the names of
  its bound variables erased. It covers the statement only: a new proof keeps
  it, and so does a change to a definition that the statement names. The human
  ruled the statement-only pin on 2026-12-05.
- `#pin_headline` fails the Lean build when a listed declaration is missing,
  when its pin changed, or when it rests on an axiom other than `propext`,
  `Classical.choice` and `Quot.sound`. Its message gives the new pin.
- Only the human changes the list or a pin. A pull request that touches the
  file waits for the human to queue it (ADR-2026-12-05-0931). An agent that
  cannot prove a headline result as stated opens a `human-ready` issue.

## Why

Agents prove under pressure, and the cheapest way out of a hard goal is a
weaker statement. The spec's fingerprints (ADR-2026-11-05-2012) already catch
every change to a statement or a definition, but the pull request that makes
the change also re-pins them, so they ask for a second look and stop nothing.
A short list that only the human re-pins guards the results that give koan its
meaning, at a cost the human chose to pay.

## Rejected alternatives

- **Lean's `lake comparator`.** It needs a challenge module that restates each
  statement over the same definitions, two sandboxed builds, and its sandbox
  cannot see `tests/dialects/`, which `KoanTest` reads.
- **Pinning each statement with the definitions it reaches.** It also catches
  a changed printer or validity rule, but trips on almost every extension of
  the spec.
- **Required review from a code owner.** Every agent opens its pull requests
  as `pmatos`, and GitHub does not let an author approve their own.
