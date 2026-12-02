# Unsafe Mojo is allowed only where monk wraps libc, with a reason at each call

Status: accepted
Tier: direction; area: rust-ir-and-tools

## Decision

- **One module may hold unsafe code**: `src/monk_sys/libc.mojo`, which wraps
  every call into libc that monk makes. There, `external_call` and a
  buffer's `unsafe_ptr` are allowed, and nothing else that is unsafe.
- **Each call says why it is safe.** Every `external_call` has a comment
  that starts with `# Safe:` on the lines just above it.
- **Everywhere else, no unsafe word.** In every other `.mojo` file under
  `src/` and `tests/`, a word that names unsafe code fails: any word
  holding `unsafe`, the any and untracked origins, `external_call`, MLIR,
  `rebind` and manual allocation. The rest of monk calls libc through
  `libc.mojo`'s functions.
- **The `mojo-unsafe` hook checks it**, `scripts/check_mojo_code.py
  unsafe`, with comments and string literals blanked first. It catches
  careless or well-meaning changes. Review of the diff is the defence
  against a deliberately disguised one.
- **Changing it.** Another allowed word, another allowed module, or a looser
  rule needs a human ruling, and its PR edits this ADR in place.
- **No Verus.** funk's rule, that unsafe Rust needs a Verus proof with a
  listed trusted base, does not carry over: Mojo has no Verus. funk's tag
  `verus-tooling-m0` stays a record of that tooling.

## Why

The human ruled on 2026-11-30, in
[#1](https://github.com/pmatos/monk/issues/1), that monk gets a check that
rejects unsafe pointer use in Mojo, and then that the check allows
`external_call` only in one module that wraps libc, with a comment on every
call. monk needs libc for what Mojo's standard library leaves out, such as a
write that reports its error and `rename`. One module keeps every such call
in one place for review.

This weakens funk's guarantee. funk forbade unsafe code across its
workspace, and any unsafe code would have needed a Verus proof
(pmatos/funk#117). #1 lists it among the guarantees that weaken.

## Rejected alternatives

- **Banning `external_call`**, which the human rejected: Mojo's standard
  library has no `rename` and no write that reports its error (stage 0 of
  #1).
- **Running `as` and `ld` through `posix_spawn`**, which needs unsafe
  pointers, an any-origin and glibc's struct sizes written by hand. monk runs
  them through `/bin/sh -c 'exec …'` with safe code
  ([x86-64-backend.md](../decisions/x86-64-backend.md#assembly-and-linking)).
