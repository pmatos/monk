# A closed standard stream stays on /dev/null

Status: accepted
Tier: direction; area: rust-ir-and-tools

## Decision

- **A closed standard stream is `/dev/null`.** Before it runs,
  `src/main.mojo` opens `/dev/null` on each of descriptors 0 to 2 that is
  closed, as Rust's standard library did before funk's `main`. monk does
  not look behind that:
  - it reads a closed standard input as an empty text, so `-` is a parse
    error with exit 1;
  - it writes a closed standard output or standard error to `/dev/null` and
    exits with its verdict.
- **monk differs from `koan-ref` here.** `koan-ref` exits with 2 when it
  needs a closed stream. The harness never closes a standard stream, so it
  never compares them.
- **The calls are libc's.** `main.mojo` asks whether a descriptor is open
  and opens `/dev/null` through `src/monk_sys/libc.mojo`, the one module
  that may call libc (ADR-2026-11-03-0808).
- **`tests/mojo/test_closed_fds.mojo`** checks that monk behaves on a closed
  stream as it does on `/dev/null`.

## Why

funk got this behaviour from Rust's standard library. The human ruled on
2026-11-09 (pmatos/funk#168, option 2, comment 6736849889): drop the crate
and the tooling, keep the rule, and tag the tooling. The crate,
`funk-start-fds`, recorded which streams were closed; guarding its 246 lines
took about 2,150 lines of Python checkers, a Verus release downloaded in CI
and four hooks, for a case the harness never runs. The tooling waits at
funk's tag `verus-tooling-m0`, commit `0f070ff`. Of that ruling, monk
keeps the dropped crate's outcome, a closed stream on `/dev/null`; the rule
it kept, a Verus proof for unsafe Rust, does not carry over to Mojo
(ADR-2026-11-03-0808). monk gives funk's output on the same input (#1), so
it opens `/dev/null` itself.

## Rejected alternatives

- **Recording which streams were closed**, option 1 of pmatos/funk#168, so
  that monk could exit with 2 as `koan-ref` does: every pull request would
  pay for code that only serves a case the harness never runs.
