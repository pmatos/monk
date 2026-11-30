# M0 audit: the evidence that pmatos/funk#23's criteria and pmatos/funk#5's "Done when" items hold

This file records the evidence that the acceptance criteria of
[pmatos/funk#23](https://github.com/pmatos/funk/issues/23) and the four "Done when"
items of the M0 epic, [pmatos/funk#5](https://github.com/pmatos/funk/issues/5), hold.
Four stages of pmatos/funk#23 built what it checks: the spec against Lean and the
Rust side against the spec
([pmatos/funk#113](https://github.com/pmatos/funk/pull/113)), the G0 check
([pmatos/funk#114](https://github.com/pmatos/funk/pull/114)), the coverage matrix
([pmatos/funk#115](https://github.com/pmatos/funk/pull/115)) and the ports of LLVM
tests ([pmatos/funk#116](https://github.com/pmatos/funk/pull/116)). It records
evidence, not a decision, so it is not an ADR.

It was checked against `main` at `ca5fd9f`, the merge of pmatos/funk#116. There,
every item held but two points, which the pull request that adds this
file, [pmatos/funk#119](https://github.com/pmatos/funk/pull/119), mends:

- `tracer-i128`, a module at a width that the backend lowers, had only
  interpreter-only tests, so CI never ran it as native code (item 2).
  pmatos/funk#119 adds its differential tests.
- No ADR recorded the human's ruling N3, which caps widths, so S2's ADR
  read wider than the spec (item 1). pmatos/funk#119 adds an ADR for N3, which pmatos/funk#307
  later folded into S2's, ADR-2026-10-29-2007.

Line numbers are those of `ca5fd9f`; pmatos/funk#119 changes none of the files they
point into. Corpus counts include pmatos/funk#119's tests. pmatos/funk#5 stayed open after pmatos/funk#23
closed, until 2026-11-05: see the last section.

Addendum, 2026-11-03: [pmatos/funk#122](https://github.com/pmatos/funk/issues/122)
came after this audit and changes five of its facts; the evidence below
is that of `ca5fd9f`, and pmatos/funk#122 did not check it again. The core op set
has 25 ops: `poison` is a constant whose result is poison, of class
`propagates`, so 19 ops propagate and six are exceptions, and S1
(ADR-2026-10-29-2006) was refined to add it; pmatos/funk#307 later folded those
refinements into S1. The coverage matrix has 783 cells, each with a test (ADR-2026-11-03-0557).
The LLVM ports write LLVM's poison constant with `poison`, not
`shl %n, %n`
([testing-and-harness-corpus.md](decisions/testing-and-harness-corpus.md#how-cases-are-chosen-and-rewritten)).
`poison` is a core word for the G0 checks (ADR-2026-11-03-0600).

Addendum, 2026-11-05: the close-out of pmatos/funk#5 checked this audit again on
`main` at `28b6f37`, after all 43 sub-issues of pmatos/funk#5 had closed, and found
every "Done when" item met; the
[rulings comment](https://github.com/pmatos/funk/issues/5#issuecomment-6506908304)
on pmatos/funk#5 records its result. The figures below stay those of `ca5fd9f`.
At `28b6f37`, `scripts/check-harness.sh` ends with
`20818 checks: 20818 passed, 0 failed, 0 invalid`: 277 corpus texts
(273 modules and 4 non-canonical inputs), 877 modules that Rust printed
(600 from its generator and the 277 texts), 496 must-reject texts,
11,427 differential tests and 7,741 interpreter-only tests. The core op
set has 25 ops, and the coverage matrix 783 cells, each with a test.
`.github/workflows/ci.yml` runs `pre-commit run --all-files` at line
109, and CI run 42014416532 passed every hook at `28b6f37`. pmatos/funk#117 added
four hooks in PR pmatos/funk#118: `verus-proof`, `verus-report-test`, `unsafe-code`
and `unsafe-code-test` (ADR-2026-11-03-0808; the Verus pin is now on
[rust-ir-and-tools.md](decisions/rust-ir-and-tools.md#unsafe-code)). S7's
ADR was then refined by koan's own Lean calculus, which pmatos/funk#307 later folded
into it, ADR-2026-10-29-2009, and H8's ADR,
ADR-2026-10-29-2013, now also records the human's choice 16, the spelling
of a source range.

## The Lean criteria

pmatos/funk#23 asks that Lean have, with no `sorry`, the five items of the first
column. Each is on `main`:

| Criterion | Lean declaration | Where |
| --- | --- | --- |
| `LawfulDialectText CoreDialect` | `Koan.Core.lawfulDialectText`, and the instance `Koan.instLawfulDialectTextCoreDialect` made from it | `lean/Koan/Core/TextLaws.lean:348`, `:357` |
| `LawfulDialectPoison CoreDialect` | `Koan.Core.lawfulDialectPoison`, and the instance `Koan.instLawfulDialectPoisonCoreDialect` | `lean/Koan/Core/Lawful.lean:99`, `:106` |
| pmatos/funk#11's proof of `PrintThenParse` | `Koan.printThenParse`, for every dialect whose text is lawful, and `Koan.Core.printThenParse` | `lean/Koan/Text/PrintParse.lean:51`, `:90`; the property is at `lean/Koan/Text/RoundTrip.lean:117` |
| `ValidIsWellFormed` for the core dialect, through `validIsWellFormed` | `Koan.Core.validIsWellFormed`, defined as `Koan.validIsWellFormed` | `lean/Koan/Core/TextLaws.lean:360`, `lean/Koan/Text/RoundTrip.lean:188`; the property is at `RoundTrip.lean:145` |
| `FuelMonotone`, `Progress` and `NeverStuck` for every valid function | `Koan.Core.fuelMonotone`, `Koan.Core.progress` and `Koan.Core.neverStuck`, from `Koan.Core.runsWell` | `lean/Koan/Core/ValidRuns.lean:90`, `:96`, `:102`, `:81`; the properties are at `lean/Koan/Execution/Fuel.lean:77`, `:87`, `:91` |

`#print axioms` gives `[propext, Classical.choice, Quot.sound]` for each
of the 12 declarations of the second column, `Koan.Core.runsWell`
included: Lean's three standard axioms, with no `sorryAx` and no axiom of
native evaluation. To run it, build `lean/` with
`scripts/build-spec.sh --lean`, then run Lean 4.35.0's `lean`, with
`LEAN_PATH=lean/.lake/build/lib/lean`, on a file outside `lean/` that
imports `Koan` and prints the axioms of each name.

The check that keeps this true is `#check_axioms`, the last command of
`lean/KoanTest.lean`. It fails the build of `lean/` when any of its
declarations depends on an axiom other than the three standard ones and
the axioms of native evaluation that it confirms by running their claims
again, so `sorryAx` fails it, and `lake build --wfail` fails on a `sorry` in
an `example` (ADR-2026-10-30-1452). The `koan-spec`
hook runs both on every pull request. The word `sorry` appears in `lean/`
only in the prose of `lean/KoanTest/Axioms.lean`.

What the statements cover, against the criteria's words:

- `Core.fuelMonotone`, `Core.progress` and `Core.neverStuck` assume
  `M.Valid` and `f ∈ M.funcs`, and hold for every argument vector of
  `f`'s parameter types, poison included. So they hold for every function
  of every valid core module, branches, loops, calls and recursion
  included. They need the whole module to be valid, not only `f`, since a
  call runs its callee. The narrower theorems for pmatos/funk#10's tracer subset
  (`Core.tracer_*`) and for functions with no call (`Core.callFree_*`)
  came first; they are not the evidence.
- `PrintThenParse` is about well-formed modules (ADR-2026-10-29-2014).
  Every valid module is well formed, so it holds for valid modules too
  (`Module.Valid.parse_print`, `lean/Koan/Text/PrintParse.lean:78`).
  `koan-ref` parses with `KoanRef.parse`, which `KoanRef.parse_eq_parse`
  proves equal to the spec's `Koan.parse` (ADR-2026-10-30-1450).
- `lean/KoanTest/G0.lean` restates `PrintThenParse`, `ValidIsWellFormed`,
  `FuelMonotone`, `NeverStuck` and `Progress` for any dialect, so a change
  that narrows them to the core dialect fails the build (pmatos/funk#114).

No item is missing, and none is weaker than pmatos/funk#23 states it.

## Epic pmatos/funk#5's "Done when" items

### 1. Every decision is an accepted ADR, and the spec is complete and rendered in CI

| Decision of pmatos/funk#5 | ADR | Status line |
| --- | --- | --- |
| E0, effect ordering | ADR-2026-10-29-2005 | accepted |
| S1, poison and `freeze` | ADR-2026-10-29-2006 | accepted; refined then, folded into S1 by pmatos/funk#307 |
| S2, integers `iN` | ADR-2026-10-29-2007 | accepted; refined then, folded into S2 by pmatos/funk#307 |
| S4, refinement | ADR-2026-10-29-2008 | accepted; refined then, folded into S4 by pmatos/funk#307 |
| S7, semantics in Lean | ADR-2026-10-29-2009 | accepted |
| H1, block arguments | ADR-2026-10-29-2010 | accepted |
| H2, isolated from above | ADR-2026-10-29-2011 | accepted |
| H3, globals by symbol | ADR-2026-10-29-2012 | accepted |
| H8, source locations | ADR-2026-10-29-2013 | accepted |
| P3, one text format | ADR-2026-10-29-2014 | accepted |
| P1, literate Lean spec | ADR-2026-11-05-2012, which holds P1 now | accepted |
| G0, any hardware | ADR-2026-10-29-2016 | accepted; refined then by ADR-2026-10-30-1146 and ADR-2026-11-03-0600 |

The decisions that the epic's work list asks for were ADRs too when the
audit was made: `freeze` in the oracle (ADR-2026-10-29-2017), koan's own
Lean calculus after the spike of pmatos/funk#24 (now in ADR-2026-10-29-2009), assembly
through GNU `as` and `ld`
([x86-64-backend.md](decisions/x86-64-backend.md#assembly-and-linking)) and
spilling every value
([x86-64-backend.md](decisions/x86-64-backend.md#frames-and-slots)). None
was superseded. pmatos/funk#307 later folded the last two into x86-64-backend.md, where
they still hold.

S2's ADR says that the IR and the Lean interpreter accept any `N >= 1`,
but the human's ruling N3 (part 3 of the rulings on pmatos/funk#8, 2026-10-30, in
the [rulings comment](https://github.com/pmatos/funk/issues/5#issuecomment-6506908304)
on pmatos/funk#5) caps widths at 16,777,215, MLIR's limit. Lean (`maxWidth`,
`lean/Koan/Core/Types.lean:30`) and Rust (`MAX_WIDTH`,
`crates/monk-ir/src/dialects/core/types.rs:13`) follow N3, but no ADR
held it until pmatos/funk#119 added an ADR that records N3 and refines S2, which
pmatos/funk#307 later folded into ADR-2026-10-29-2007. It changes no semantics: the spec already said so.

The spec is literate Lean rendered with Verso. `docs/spec/KoanSpec.lean`
renders 115 modules of `lean/` in the Wasm spec's four chapters (abstract
syntax at line 51, validation at 69, execution at 97, text format at
211), then the ADRs as an appendix (293). The Lean definitions are the
normative spec. It is complete enough to implement from:

- every op of the M0 op set, 24 in all at `ca5fd9f` and 25 since pmatos/funk#122
  added `poison`, has its text (`Core.lawfulDialectText`
  covers each), its validation rule and its execution rule
  (`Core.lawfulDialectPoison` proves that every valid instance of every
  op but `call` is total; `call` runs its callee, ADR-2026-10-29-2006);
- `monk-ir`, `monk` and `monk-x86-64` implement it, and the harness checks
  them against it (item 2);
- pmatos/funk#113 read every chapter's prose against its Lean definitions, and the
  Rust verifier, parser, printer and backend against the spec, and fixed
  each mismatch it found, all in prose and comments. No Rust behaviour
  disagreed with the spec.

The `koan-spec` hook (`scripts/build-spec.sh`) builds `lean/` with
`--wfail`, checks the axioms and renders the document on every pull
request. `.github/workflows/pages.yml` publishes it from every push to
`main` at <https://p.ocmatos.com/monk/>
([spec-site.md](decisions/spec-site.md#publishing-the-site)).

### 2. Lean and Rust agree on every corpus program, and native results refine Lean's

The steps of `scripts/check-harness.sh`, run on the corpus of pmatos/funk#119, end
with `19697 checks: 19697 passed, 0 failed, 0 invalid`:

| Check | Count |
| --- | --- |
| `monk verify` and `koan-ref validate` accept a text of the corpus | 261: 257 modules, 4 non-canonical inputs |
| They accept a module that Rust printed (`crates/monk-ir/examples/koan_texts.rs`) | 861: 600 from its generator, and the corpus's 261 texts as Rust prints them |
| They give a must-reject text the same verdict, and a parse error the same line and column | 488 |
| A differential test: native code's result refines `koan-ref`'s | 11,031 |
| An interpreter-only test: `koan-ref` gives the expected result | 7,056 |

`scripts/harness/check_invalid.py` also passes: the harness reports the
fixture with a frozen divisor invalid
([testing-and-harness.md](decisions/testing-and-harness.md#the-invalid-verdict-is-itself-tested)).
The `koan-ref-test` and `koan-round-trip` hooks check that `koan-ref fmt`
reprints each text Rust prints, byte for byte (item 3).

The harness builds, with `monk build`, the 184 modules that have a
differential test, and no other (`scripts/harness/checks.py:78-80`). By
the corpus format, only `koan-ref` runs an interpreter-only test
(ADR-2026-10-30-2050). Why each one is interpreter-only, with each test
counted once, under the first reason in this order that applies:

| Reason | Tests |
| --- | --- |
| Its module has a width that the backend rejects, as S2 asks (`crates/monk/tests/build.rs:61`) | 3,935 |
| `koan-ref` gives UB, which any native behaviour refines; as a differential test it would be invalid | 669 |
| It names the choices of a path through `freeze` | 175 |
| `koan-ref` gives poison in a result, which any native value refines | 1,323 |
| The run never ends, so it runs out of fuel | 82 |
| A defined result, with a differential test of the same function on the same arguments | 658 |
| A defined result, with no such differential test | 214 |

Of those 214, 14 recurse deeper than 20 calls, in `recursion-i8` and
`recursion-i128`: the cap that pmatos/funk#107 restated, which stays. Deeper
differential runs are an option, not a requirement
([comment](https://github.com/pmatos/funk/issues/23#issuecomment-6592996398)
on pmatos/funk#23), since the human ruled on 2026-10-30 that no depth is an M0
acceptance bar. The other 200 fill interpreter-only cells of the coverage
matrix (pmatos/funk#115). Each of them runs a function that a differential test of
the same module runs as native code on other arguments.

At `ca5fd9f`, `tracer-i128` held 52 more runs with a defined result and
no differential test, at `i128`, which the backend lowers. It was a
corpus program that CI never ran as native code. pmatos/funk#119 repeats each of
those runs as a differential test, 51 in all, since two of them differ
only in their fuel, and native code gives `koan-ref`'s result on each.

Of the 257 modules, the harness does not build 73: 64 hold a width that
the backend rejects, `empty` has no test, and eight at the backend's
widths have only interpreter-only tests: `fuel` and `fuel-call` (every
run runs out of fuel) and the six `poison-div-iN` (every run gives UB or
poison). `monk build` accepts those eight too.

So `koan-ref` and the Rust tools agree on every text of the corpus, and
native code refines `koan-ref` on every one of the 11,031 runs that it
makes, in every module with a differential test. Every module at the
backend's widths with a run that has a defined result is one of them.

### 3. Round trips hold in Rust and across Rust and Lean, under fuzzing

- **Lean** proves both round trips for well-formed modules
  (`printThenParse`, `parseThenPrint`, above).
- **Rust**, in the `rust-test` hook: `crates/monk-ir/tests/corpus.rs`
  prints every canonical text, `llvm/` included, back byte for byte, and
  parses each non-canonical input to its canonical form.
  `crates/monk-ir/tests/property.rs` fuzzes: 600 generated modules
  (`generate::ROUND_TRIP_MODULES`) are valid and give
  `parse(print(m)) == m` and `print(parse(t)) == t` (line 18), and
  between them hold every op with every flag set, loops, block arguments,
  width changes, every location kind and zero, one and several results
  (lines 31 to 232); random layout parses to the same module (299);
  mutated texts and random token soup never make the parser panic, and
  every text it accepts round-trips (320, 352).
- **Across Rust and Lean**, in the `koan-round-trip` hook
  (`scripts/check-koan-ref.sh round-trip`): Rust prints the 261 texts of
  the corpus and the 600 generated modules
  (`crates/monk-ir/examples/koan_texts.rs`), and `koan-ref` parses and
  reprints each one, byte for byte.

### 4. CI runs all of it on every pull request

`.github/workflows/ci.yml` runs on every pull request and every push to
`main`, and its job runs `pre-commit run --all-files` (line 95). Every
check above is a hook of `.pre-commit-config.yaml`: `koan-spec`,
`rust-fmt`, `rust-clippy`, `rust-test`, `koan-ref-test`,
`koan-round-trip`, `koan-harness`, `koan-harness-test`, `coverage-matrix`,
`g0` and `g0-test`. The ruleset of `main`
(`.github/rulesets/main.json`, live and active as ruleset 26023009)
requires the checks `pre-commit` and `PR title` on every merge. CI run
41607172439 at `ca5fd9f` passed every hook.

## pmatos/funk#23's acceptance criteria

| Criterion | Evidence |
| --- | --- |
| The coverage matrix, generated by a script, every cell covered | `docs/coverage/README.md`, written by `scripts/harness/coverage.py` (ADR-2026-11-03-0557). The `coverage-matrix` hook fails when it is stale or a cell has no test: 769 cells, 769 with a test. Its `ret`, `call` and `func` rows count functions and calls with no, one and several results, on both sides (pmatos/funk#115). |
| The LLVM ports, each with its source and licence | `tests/koan/llvm/`: 34 modules and 1,501 tests (1,018 differential, 483 interpreter-only) from llvm-project `7a941dfb` (`llvmorg-23.1.4`), beside LLVM's `LICENSE.TXT` and a notice, `README.md`. Each sidecar names its source file and commit, and each test its LLVM function; `scripts/harness/corpus.py` checks both and the licence's SHA-256 (ADR-2026-11-03-0643, [testing-and-harness-corpus.md](decisions/testing-and-harness-corpus.md#how-cases-are-chosen-and-rewritten), pmatos/funk#116). |
| The spec's prose matches Lean, and Rust matches the spec | pmatos/funk#113, above. At `ca5fd9f` no prose in `lean/`, `docs/spec/` or `tests/koan/README.md` points ahead to a landed M0 ticket: "Until pmatos/funk#20" in `lean/KoanTest/Run.lean` and `Runs.lean`, and "until pmatos/funk#31" in `tests/koan/README.md`, tell what came before. |
| The G0 check passes, each violation fixed | pmatos/funk#114: the four points hold, and the one gap, a default poison class, is fixed. The checks are `crates/monk-ir/tests/g0.rs` (`rust-test`), `scripts/check_g0.py` (`g0`) with its tests (`g0-test`) and `lean/KoanTest/G0.lean` (ADR-2026-11-03-0600). |
| The Lean criteria | The first section. |
| Every "Done when" item, with evidence | The second section. |
| `pre-commit run --all-files` passes | CI's `pre-commit` check runs exactly that: run 41607172439 at `ca5fd9f`, and the run of the pull request that adds this file. |

## What stays open

Nothing, as of pmatos/funk#5's close-out on 2026-11-05, at `28b6f37`. This section
listed three points, and none stays open:

- pmatos/funk#41, pmatos/funk#47 and pmatos/funk#55, the performance and depth work, and pmatos/funk#117 (Verus),
  which this section listed as pmatos/funk#5's other open sub-issues, are closed:
  by PRs pmatos/funk#125, pmatos/funk#144, pmatos/funk#131 and pmatos/funk#118. pmatos/funk#5 has no open sub-issue.
- The 20-deep cap on differential recursion stays, as pmatos/funk#107 restated it.
  It is a rule of the corpus (`tests/koan/README.md`), not open work.
- The human answered the question on the `typos` check in pmatos/funk#124: no
  exception for `tests/koan/llvm/`. PR pmatos/funk#127 ported the three functions of
  LLVM's `rem.ll` under the corrected spelling
  ([testing-and-harness-corpus.md](decisions/testing-and-harness-corpus.md#names-the-spelling-check-rejects)).
