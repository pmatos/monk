# The Lean build fails on sorry, untrusted axioms, unsafe code and any warning, and trusts native evaluation only in tests

Status: accepted
Tier: direction; area: spec-site

## Decision

- The root of `KoanTest` imports every module of `lean/`. The library
  `KoanCheck`, one module that imports it, runs
  `#check_axioms Koan KoanRef KoanTest` as its last command. It fails, naming
  each declaration, on one that:
  - depends on an axiom other than `propext`, `Classical.choice`,
    `Quot.sound` or, in a module of `KoanTest`, an axiom of native
    evaluation;
  - is `unsafe`, or is an opaque constant with an `_unsafe_rec`, which is
    what `partial` makes;
  - has an `implemented_by` or an `extern` attribute.

  It also fails when a `.lean` file of `lean/`, other than its own, is not
  imported by it or lies outside the roots it names, when a root has no declaration, and
  when any text follows it.
- An axiom counts as native evaluation only when its claim is `e = true`
  for a closed `e : Bool` and the check runs `e` again and gets `true`
  ([the page](../decisions/spec-site-lean-build.md#what-lean-code-in-lean-may-not-do)
  has the exact test). So `native_decide`, `decide +native` and native
  `bv_decide` are allowed in `KoanTest` only. The human ruled to trust Lean's
  compiler on 2026-10-30, in pmatos/funk#52, and on 2026-12-05 limited that
  trust to the tests: the spec, `Koan`, and what `koan-ref` runs, `KoanRef`,
  rest on the standard axioms alone ([proof-trust.md](../proof-trust.md)).
- Lean's own `T.ctorIdx` and `T.ctorIdx._impl`, which Lean v4.36.0 makes
  for each inductive type with more than one constructor, are exempt from
  the bans on `unsafe` and `implemented_by`, in exactly the shape that Lean
  makes them
  ([the page](../decisions/spec-site-lean-build.md#what-lean-code-in-lean-may-not-do)
  has the test). The human ruled this on 2026-11-26, in pmatos/funk#511.
- A `@[csimp]` swap rests on `propext`, `Classical.choice` and `Quot.sound`
  alone. The human accepted this narrowing on 2026-11-02, in pmatos/funk#52.
- `scripts/build-spec.sh` builds `lean/` with `lake build --wfail`, so any
  warning fails the build, a `sorry` inside an `example` included. The human
  ruled this on 2026-10-30, in pmatos/funk#52. A toolchain bump that deprecates a name
  used in `lean/` fixes those uses in the same PR. The build in `docs/spec/`
  stays a plain `lake build`, because Verso's build can warn about code we
  do not own.
- Code that must be `partial`, `unsafe` or `extern` stays out of `lean/`
  until this ADR is edited to allow it.
- Every night, `scripts/check-lean-kernel.sh` replays every declaration of
  `lean/` through the kernel, from scratch, with the toolchain's
  `leanchecker --fresh`. The human ruled on 2026-12-05 that it runs nightly,
  not on each pull request.

## Why

`koan-ref` runs the definitions that the proofs are about, so the code that
Lean compiles must not differ from them, and no proof may rest on a claim
nobody checked. An `example` is not a declaration, so the check never sees
one; only `--wfail` catches a `sorry` in it. The check reads the environment
that the elaborator built, so the nightly replay checks it again with the
kernel alone. Native evaluation adds Lean's compiler and runtime to the
trusted base, so only tests may lean on it, and the bans on `unsafe`,
`partial`, `implemented_by` and `extern` keep compiled code equal to the
proved definitions. A swap proved from a native axiom could make that
axiom's false claim run as `true` when the check runs it again. Lean needs
`T.ctorIdx` to build `noConfusion`, so no inductive type with more than one
constructor can avoid the generated pair; its `_impl` only reads the tag
that the runtime keeps as the constructor's index.

## Rejected alternatives

- **A text search for `sorry`, `partial` and the rest.** It cannot see
  axioms used through other declarations, nor code that a macro writes, and
  prose may use the words.
- **`#print axioms` for each theorem.** A missing line passes in silence.
- **A separate executable or hook that loads the built modules.** It is a
  second Lake entry point to guard.
- **A text check that bans `native_decide`.** Proposed, then dropped when the
  human chose to trust the compiler.
- **Native evaluation anywhere in `lean/`.** It was allowed until 2026-12-05;
  only two test theorems used it, and general theorems already covered them.
- **The kernel replay on each pull request.** It takes about two and a half
  minutes; nightly was ruled enough, since `#check_axioms` runs on each one.
- **Staying on Lean v4.35.0** until Lean can drop only the `implemented_by`
  of `T.ctorIdx`.
- **Keeping warnings as warnings.** A `sorry` inside an `example` would pass.
