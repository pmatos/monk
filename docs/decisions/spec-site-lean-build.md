# Current decisions: the Lean build

This page continues [spec-site.md](spec-site.md). It says how koan's Lean code
is pinned and built, and what Lean code in `lean/` may do. It is the record:
when this page and an ADR disagree, the page wins, and the ADR is fixed or
deleted (ADR-2026-11-09-1610).

## Toolchain and packages

`lean/lean-toolchain` is the one pin (ADR-2026-10-29-2135). It names a stable
Lean release, now `leanprover/lean4:v4.36.0`. `docs/spec/lean-toolchain` is a
symlink to it. Verso's `{includeLiterate}` runs `elan run <toolchain> lake
query` in the document's directory, so `docs/spec/` needs that file.
Nightlies and release candidates are not used.

Rejected: a nightly toolchain. Verso and Mathlib tag stable releases, and
nightlies are hard to reproduce.

`lean/` is the Lake package `koan`, with no dependencies. That means no Mathlib,
no Verso and no LeanMLIR. Adding a dependency means editing
ADR-2026-10-29-2135 and this page first. Its `lakefile.lean` sets `doc.verso`
and turns off `doc.verso.suggestions`. It is a Lean file because TOML cannot
set both options. Its empty `lake-manifest.json` is committed.

Rejected: depending on Mathlib. Nothing in the spec needs it, and it adds
thousands of modules and a cache to keep working. Rejected too: chapters as
Verso documents with `lean` code blocks, which would make `koan`, and `koan-ref`
with it, depend on Verso.

The package has three default targets
([testing-and-harness.md](testing-and-harness.md#lean-tests-and-the-checks-of-koan-ref)).
The library `Koan` is the spec. The library `KoanRef` and the executable
`koan-ref` hold what is not the spec. The library `KoanTest` holds the Lean
tests. So `lake build` in `lean/` builds the spec, `koan-ref` and the tests, and
runs the tests. The document renders `Koan` only.

`docs/spec/` is the Lake package `koanspec` (ADR-2026-10-29-2135). It requires
`koan` by path and `verso` at the git tag named like the toolchain. Its
`lake-manifest.json` is committed. `KoanSpec.lean` is the document. It holds the
chapter order, the prose that belongs to no definition and the include lines.
The `KoanSpec` library needs an `input_dir` target over `lean/Koan`. So any change
to a source rebuilds the document, even one that leaves compiled code unchanged.

With `doc.verso`, Lean checks module and declaration docs at build time. A
`{name}` reference must name a constant that is already defined. So prose that
names a definition must come after it.

A toolchain bump is one PR. It changes `lean/lean-toolchain` and the `verso` rev
to the same new stable tag. It runs `scripts/build-spec.sh --update`. It commits
both files and the updated `docs/spec/lake-manifest.json`. Never run a bare
`lake update`. A bump that deprecates a name used in `lean/` fixes those uses in
the same PR (ADR-2026-10-30-1452).

## The build script and its guards

`scripts/build-spec.sh [--update] [OUTPUT_DIR]` is the one build command
(ADR-2026-10-29-2135). It runs `lake build --wfail` in `lean/`
(ADR-2026-10-30-1452). Then it runs `lake build verso-literate`, `lake build`
and `lake exe koanspec --output OUTPUT_DIR` in `docs/spec/`. Each
`{includeLiterate}` runs `lake query`, which builds
Verso's `verso-literate` executable when it is missing; on a cold cache the
chapters elaborate in parallel, and their builds of that one file race, so the
script builds it first. The output defaults to
`docs/spec/_out`, which git ignores. `--update` runs `lake update` in
`docs/spec/` under the guards below, then builds as usual.

The `KoanSpec` library needs `@koan/Koan:literate`, Verso's literate facet of
every module of the library `Koan`. So Lake builds those JSON files as parallel
jobs before any module of `KoanSpec`, and rebuilds a module of `KoanSpec` when
one of them changes. `{includeReadable}` then reads the JSON of a module of
`Koan` from `docs/spec/.lake/build/literate/` (`literateJson` in
`KoanSpecSite/ReadableElab.lean`). For a module of `KoanRef`, or when that
file is missing, it runs `lake query`, which builds the one facet. The human
approved this performance ticket on 2026-11-09, in pmatos/funk#255
([#56](https://github.com/pmatos/monk/issues/56)). On 4 cores, a cold build of
`KoanSpec` fell from 18.5 to 9.5 minutes: a `lake query` per section had cost
about 1.7 s, one after another in each chapter. Rejected: building the facets
first in `scripts/build-spec.sh` and keeping `lake query` per section, 14.6
minutes. Rejected: reading the JSON of a module of `KoanRef` too; `needs` names
only `Koan`, so that file could be stale.

`scripts/build-spec.sh --lean` builds `lean/` alone, under the same guards
([testing-and-harness.md](testing-and-harness.md#lean-tests-and-the-checks-of-koan-ref)).
`koan-ref` is then `lean/.lake/build/bin/koan-ref`. Every script and hook that
needs `koan-ref` calls this mode.

Every Lake run in `lean/` or `docs/spec/` goes through the script or applies
both of its guards (ADR-2026-10-29-2135):

- Unset each variable that `git rev-parse --local-env-vars` lists. Git hooks
  set variables such as `GIT_DIR`, and those override a package clone's own
  repository.
- Set `GIT_CEILING_DIRECTORIES` to `lean/.lake/packages` and
  `docs/spec/.lake/packages`. Git then cannot climb from a broken clone to this
  repository.

Rejected: setting `GIT_CEILING_DIRECTORIES` to the repository root. It would
also stop git from finding this repository from `docs/spec/`.

Without the guards, Lake's git calls can rewrite this repository's `origin` and
move its `HEAD`. When Lake fails with "not a git repository", the guard has
stopped git at a broken clone. Delete that package's directory under
`.lake/packages` and rebuild. The script also unsets `GH_TOKEN` and
`GITHUB_TOKEN`, because lakefiles and elaboration can run arbitrary code. The
LeanMLIR spike runs Lake outside both packages, and its report,
`docs/spikes/leanmlir.md`, says how to guard those runs.

The build needs `elan` on `PATH`, and the script adds `~/.elan/bin` when it is
not there. `scripts/ensure-hooks.sh` warns when elan is missing and says how to
install it.

The `koan-spec` hook runs the script. It renders the spec, including the ADRs
([the ADR appendix](spec-site.md#the-adr-appendix-and-its-citations)).
Run `pre-commit run koan-spec --all-files --hook-stage manual` locally to
check an edit. A fresh clone or worktree can take several minutes to build.

The `lean` job of `ci.yml` selects the manual stage for `koan-spec`
(ADR-2026-11-05-1408). It installs elan and the pinned toolchain, and it is
the one job that saves the Verso build. CI caches the toolchain and
`docs/spec/.lake/packages`, keyed on the toolchain file and the document's
manifest. The cache is saved once Verso is built, even if
a later hook fails. A cancelled run does not save it. On a pull request, CI
also restores `lean/.lake/build` and `docs/spec/.lake/build` from `main`, and
`main` builds them from scratch
([process-ci.md](process-ci.md#lean-builds)). `koanspec` renders the document
from its sources on every build.

The elan tarball is cached too
([process-ci.md](process-ci.md#installer-downloads)). `scripts/ci-install.sh
elan` downloads it only on a cache miss. It checks the file against its SHA-256
on every run. The `lean` job saves that cache. `pages.yml` only restores it.

Rejected: `leanprover/lean-action`. A checksummed elan tarball needs no
third-party action.

## What Lean code in lean/ may not do

The Lean build runs an axiom check over `lean/` (ADR-2026-10-30-1452).
`KoanTest/Axioms.lean` defines the command `#check_axioms`. The root of
`KoanTest` imports every module of `lean/`. The library `KoanCheck`, one module
that imports it, runs `#check_axioms Koan KoanRef KoanTest` as its last command.
The check names each declaration of those libraries, or of `KoanCheck`, that
does one of these:

- depends on an axiom other than `propext`, `Classical.choice`, `Quot.sound` or,
  in a module of `KoanTest`, an axiom of native evaluation;
- is `unsafe`, or is an opaque constant with an `_unsafe_rec`, which is what
  `partial` makes;
- has an `implemented_by` or an `extern` attribute.

So `sorry`, every other axiom, `unsafe`, `partial`, `implemented_by` and
`@[extern]` are banned in `lean/` (ADR-2026-10-30-1452). Code that must be
`partial`, `unsafe` or `extern` stays out of `lean/` until ADR-2026-10-30-1452
and this page are edited to allow it.

One pair that Lean generates is exempt from the bans on `unsafe` and
`implemented_by`. Since v4.36.0, Lean makes a `T.ctorIdx` for each inductive
type `T` with more than one constructor. It gives the index of a value's
constructor by `T.casesOn`. Lean marks it `implemented_by T.ctorIdx._impl`, an
`unsafe` definition that reads the tag the runtime keeps in the value
(`getObjTagNat`). Lean needs `T.ctorIdx` to build `noConfusion`, so turning it
off with `genCtorIdx false` breaks every such type. The check accepts the pair
only in the shape that Lean makes: `T` is an inductive type with more than one
constructor, `T.ctorIdx` is the `casesOn` that gives each constructor its
index, and `T.ctorIdx._impl` has its type and only calls `getObjTagNat` on its
last argument. Every other check still applies to both. So the trusted base
also includes the compiler and runtime keeping a constructor's index as its
tag. The human ruled this on 2026-11-26, in pmatos/funk#511: every large Lean project and
Mathlib must accept the pair on v4.36.0. `KoanTest/AxiomsCtorIdx.lean` tests
that a hand-written `implemented_by` and a forged pair are still rejected.

Rejected: staying on v4.35.0 until Lean offers an option that drops only the
`implemented_by`.

Rejected: a text search for `sorry`, `partial` and the rest. It cannot see the
axioms a declaration uses through other declarations, nor code that a macro
writes, and prose may use the words. Rejected too: `#print axioms` for each
theorem, where a missing line passes in silence, and a separate executable or
hook that loads the built modules, a second Lake entry point to guard.

Native evaluation is allowed in the tests, `KoanTest`, only. The human ruled
on 2026-10-30, in pmatos/funk#52, to trust Lean's compiler, and on 2026-12-05
limited that trust to the tests (ADR-2026-10-30-1452,
[proof-trust.md](../proof-trust.md)): a declaration of `Koan` or `KoanRef`
that rests on a native axiom fails the check. When `decide` is too slow
there, use `decide +kernel`, a proof by hand or a general lemma.
`KoanTest/AxiomsNative.lean` tests both sides. This covers `native_decide`,
`decide +native`, and `bv_decide` when it uses native evaluation. An axiom
counts as native evaluation only when all of these hold:

- its name ends in `_native`, a tactic's name, and a part that starts with
  `ax_`;
- its type is `e = true` for a closed term `e : Bool`;
- the check compiles and runs `e` again with `Lean.Meta.nativeEqTrue` and gets
  `true`.

Rejected: a text check that banned `native_decide`. It was proposed, then
dropped when the human chose to trust the compiler.

The trusted base therefore includes Lean's compiler and the runtime that
evaluates compiled code. A `@[csimp]` swap stays allowed, because each one is
proved. It must rest on the three standard axioms alone; the human accepted
this narrowing on 2026-11-02, in pmatos/funk#52. The check rejects a swap that depends on
an axiom of native evaluation: the check runs a claim again with every swap
applied, so a swap proved from a native axiom could make that axiom's false
claim run as `true`. A toolchain that changes how native evaluation is
recorded needs the check updated in the same PR.

The check also fails in these cases (ADR-2026-10-30-1452):

- A `.lean` file in `lean/` is not imported by `KoanCheck`.
- A `.lean` file's module is not under a root the check names.
- A root has no declaration, so a renamed library is not skipped in silence.
- Any text but white space follows the check.

Lake builds only the modules that a library's root imports. A file in
`lean/Koan/` that nothing imports is never built or checked, yet the spec could
still render it with `{includeLiterate}`; so it fails. `lakefile.lean`,
`KoanCheck.lean` itself and hidden directories such as `.lake` are exempt from
the file checks.
`KoanTest/Axioms.lean` imports Lean's own modules, such as
`Lean.Util.CollectAxioms`. They are part of the toolchain, not a dependency of
the package `koan`.

So a new module of `lean/` is imported by the root of `KoanTest`. A new library
is also named in the `#check_axioms` of `KoanCheck`. A stray `.lean` file fails
the build, tracked or not. The check runs whenever Lake builds `KoanCheck`: when
a module of `lean/` changes, and when the list of `.lean` files does, since
`KoanCheck` needs the target `sourcePaths`, which traces that list. Without it, a
warm build, local or restored in CI, would not see a new file that nothing
imports ([process-ci.md](process-ci.md#lean-builds)). That covers the
`koan-spec` hook and every script that calls `scripts/build-spec.sh --lean`. A
type that holds a list of itself writes its `Repr` instance by hand, since a
derived one is `partial`.

Any warning in `lean/` fails the build (ADR-2026-10-30-1452). The human ruled
this on 2026-10-30, in pmatos/funk#52. The `koan-spec`, `koan-ref-test`,
`koan-round-trip` and `koan-harness` hooks build `lean/`
through the script, so each fails too.
This catches a `sorry` inside an `example`, which the axiom check cannot see.
It also fails on warnings unrelated to soundness, such as an unused variable
or a deprecated name. Lean gives no warning for native evaluation, and it is
allowed in an `example` too. The build in `docs/spec/` stays a plain
`lake build`, because Verso's build can warn about code we do not own.

Rejected: keeping warnings as warnings. A `sorry` inside an `example` would
pass.

### The kernel replays lean/ every night

`#check_axioms` reads the environment that the elaborator built. Every night,
the `koan-kernel-replay` hook, of the manual stage, runs
`scripts/check-lean-kernel.sh`: it builds `lean/` and replays every declaration
that `KoanCheck` imports, Lean's own included, through the kernel with the
toolchain's `leanchecker --fresh` (ADR-2026-10-30-1452). A declaration that
reached the environment without the kernel, by `debug.skipKernelTC` or by a
metaprogram, fails it. It took about 145 seconds on four cores. The human ruled
on 2026-12-05 that it runs nightly. Rejected: running it on each pull request,
for about two and a half minutes more per Lean change.

### The headline results are pinned

`KoanTest/Headline.lean` pins the statements of koan's headline results with
`#pin_headline` (ADR-2026-12-05-0930), defined in `KoanTest/HeadlinePin.lean`
and tested in `KoanTest/HeadlinePinTests.lean`. A pin is the hash of the
declaration's type with its binders' names erased. The build fails when a
listed declaration is missing, its pin changed or it rests on an axiom other
than the three standard ones, and the message gives the new pin. Only the human
changes the file: a pull request that touches it, or any other file that judges
the proofs, waits for the human to queue it (ADR-2026-12-05-0931). The human
ruled on 2026-12-05 to pin the statement only. Rejected: pinning the
definitions each statement reaches too, which would trip on almost every
extension of the spec; the spec's fingerprints cover them for review.

### Equality on strings, numbers and bit vectors

`lean/Koan/Prelude.lean` gives `==` on `String` and `BitVec w`, and the
lawfulness of `==` on `String`, `Nat` and `BitVec w`, from decidable
equality, at a high priority. Lean v4.36.0 gives these types linear order
packages, and their `BEq` and `LawfulBEq` then come from the packages, whose
proofs use `Classical.choice` and whose `==` the kernel cannot reduce. Without
the module, 12 axiom pins of `KoanTest` gained `Classical.choice`, proofs by
`decide` in `KoanTest/ValidSum` failed, and definitions such as `icmpValues` and
the NaN choices gained `Classical.choice` too. Every root module of `lean/Koan`,
one that imports no other module of koan, imports `Koan.Prelude`, so all of koan
sees the same instances. The move to v4.36.0 found these instances by
comparing the axioms of every declaration of `lean/` on both toolchains, and
a later bump can check the same way.

Rejected: updating the axiom pins to the new axioms. That would weaken what
the proofs rest on, with no change to koan.

### A `by_cases` needs no `classical`

A `by_cases` under `lean/` on a proposition with no `Decidable` instance
needs no `classical` before it. `by_cases` turns on `Classical.propDecidable`
through `open Classical`, which uses a process-wide list of scoped extensions.
Up to Lean v4.35.0, Verso's elaboration of module docs swapped that list for an
empty one on the main thread while proofs elaborated on other threads
([leanprover/lean4#15817](https://github.com/leanprover/lean4/issues/15817)).
A `by_cases` then failed at random, not on every build, and it failed one
Pages build of `main` (pmatos/funk#184). So each such `by_cases` had `classical` before
it, which adds the instance as a local one, without the list.

v4.36.0 has the fix,
[leanprover/lean4#15839](https://github.com/leanprover/lean4/pull/15839): its
`Lean/Elab/DocString.lean` no longer swaps the list. The PR's test,
`tests/elab/versoDocModuleScoped.lean`, fails on v4.35.0 and passes on
v4.36.0. pmatos/funk#513 removed the `classical` lines that guarded only a `by_cases`.
A `classical` that is left in `lean/` is there for something else, such as an
`if` on a proposition.

Rejected: keeping the lines. They do no harm, but a reader cannot tell a proof
that needs `classical` from one that kept it for a fixed bug.
