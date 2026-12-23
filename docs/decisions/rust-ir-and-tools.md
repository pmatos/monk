# Current decisions: the IR and tools

This page says what holds today for monk's Mojo packages, its IR and op
registry, its unsafe-code rule and its speed guard. The area keeps its id,
`rust-ir-and-tools`, from funk, whose toolchain was Rust.
[rust-ir-and-tools-monk.md](rust-ir-and-tools-monk.md) continues it with the
`monk` command. The pages are the record: when a page and an ADR disagree, the
page wins, and the ADR is fixed or deleted (ADR-2026-11-09-1610).

## Packages and toolchain

monk is written in Mojo. The human ruled on 2026-11-30, in
[#1](https://github.com/pmatos/monk/issues/1), that funk is frozen and its Rust
code is ported to Mojo, as monk; the Lean in `lean/` stays as it is, and the
IR is named koan. ADR-2026-10-30-1030 records the toolchain.

The code is four packages under `src/`. `monk_ir` holds the IR, the text
format, the op registry, the dialects, the verifier, the effects and summaries
and the program generators. `monk_x86_64` is the backend. `monk_sys` wraps
every call into libc and holds the panic. `monk` is the driver. The entry
point is `src/main.mojo`, outside the packages, since a package may not hold
`main()`. Generic code for backends goes in `monk_codegen`, and optimization
passes go in `monk_opt`, which do not exist yet (ADR-2026-10-30-1228). The
tests are `tests/mojo/`. The koan texts that the Lean side and the harness
share live in `tests/koan/`, outside the packages. `monk_ir` has one
subpackage per layer: `ir`, `registry`, `dialects`, `text`, `verify` and
`generate`.

monk imports Mojo's standard library and its own packages only. JSON output,
argument parsing, big integers and the generator's random numbers are small
modules of monk's own (ADR-2026-10-30-1030).

A built `monk` needs libc only, as funk's did, and runs without the Mojo
install ([#5](https://github.com/pmatos/monk/issues/5)). The Mojo compiler
links every program against its runtime, `libKGENCompilerRTShared.so`, which
it finds through an absolute run path into the Mojo install and which pulls
in three more of Mojo's libraries and libstdc++. `scripts/build-monk.sh`
instead has Mojo compile a program to an object file and links it with cc
and `src/monk_sys/mojo_runtime.c`, monk's own C copy of the 12 runtime
functions that monk and its examples call. Every check that runs monk or an
example builds it there. The build fails when the object calls a runtime
function that the copy leaves out, as a new Mojo build may, and when the
executable needs a library other than libc. The copy prints no stack trace
on a fault and starts no thread pool, which monk does not use. Rejected:
shipping Mojo's four runtime libraries beside `monk` with a relative run
path, about 6 MB that need a recent libstdc++ on the host and Modular's
terms for redistributing them. Until #5 the human had ruled on 2026-11-30
(#1) that the port goes ahead with the dependency; this choice awaits the
human's review on #5's pull request.

`pyproject.toml` is the one pin. Its dependency group `mojo` names one
nightly build of Mojo 1.3.0, `mojo==1.3.0.dev2026113005`, and the packages
that build pins with it, from Modular's nightly index. `uv.lock` holds every
wheel with its hash. Every check runs the compiler as
`uv run --locked --group mojo mojo`, which installs the pin on first use. The
human asked for a nightly ([#3](https://github.com/pmatos/monk/pull/3)), so
that CI meets Mojo's bugs and fixes as they land. A bump is one PR. It edits
the pin and `uv.lock` together, fixes what the new compiler finds and passes
every check.

Rejected: Mojo 1.2.0, the stable release that stage 0 of #1 tested, since the
human asked for the nightly; a floating version, since a new build could turn
CI red with no change in the repository; and third-party packages, since monk
needs little of each and every dependency brings supply-chain risk and
lockfile churn.

funk's fuzz targets ran on a pinned nightly of Rust, because `cargo-fuzz`
needs one. monk's are Mojo programs on the same pin, which AFL++ runs under
QEMU ([testing-and-harness-generated.md](testing-and-harness-generated.md#fuzzing)).

Three hooks build and test the code, each through `scripts/check-mojo.sh`:
`mojo-format` (`mojo format` on each staged `.mojo` file), `mojo-build`
(`mojo precompile --Werror` on each package of `src/`, then
`scripts/build-monk.sh` on `src/main.mojo` and each example) and `mojo-test`
(builds `monk` with `scripts/build-monk.sh`, then `mojo run --Werror` on every `tests/mojo/test_*.mojo`, four at a time).
`mojo-build` and `mojo-test` use the `manual` stage. CI selects that stage
and runs both over all files (ADR-2026-10-30-1030, ADR-2026-11-05-1408).
Two more hooks read the code's words:
`mojo-placeholders` ([Placeholders](#placeholders)) and `mojo-unsafe`
([Unsafe code](#unsafe-code)). `mojo-code-test` runs their tests.
`mojo-probes` runs the probes of stage 0 of #1, in `probes/stage0/`, on the
pinned compiler.

In CI these hooks run in the `mojo` job, "Mojo suite", but for
`mojo-placeholders`, `mojo-unsafe` and `mojo-code-test`, which run in
`static`. It is one of the suite jobs behind the required gate job
`pre-commit` (ADR-2026-11-05-1408). It installs uv, GNU binutils and
valgrind, and uv installs the pinned Mojo.

### Placeholders

The `mojo-placeholders` hook, `scripts/check_mojo_code.py placeholders`,
rejects placeholders and debug prints in every `.mojo` file of `src/` and
`tests/`: an `abort` or a `raise` whose line says TODO or "not
implemented"; a function whose body is only `...` or `pass`, but a method
that a trait declares; and `print()` or `breakpoint()` in `src/`, where
monk writes through `monk.streams`. Comments and string literals are blanked
first. The human ruled on 2026-11-30 (#1) for this check, in place of the
denies of `todo!`, `unimplemented!` and `dbg!` that clippy gave funk.
Rejected: no check.

### The speed guard

The `mojo-speed` hook counts monk's instructions under cachegrind and compares
them with `scripts/mojo-speed-baseline.json` (ADR-2026-11-09-1645). It builds
`monk` with `scripts/build-monk.sh` for `x86-64-v3`, since valgrind does not
decode AVX-512, and
generates two large inputs. It runs `monk fmt --check`,
`monk verify` and `monk build` on each. A count fails when it is more than 10%
above the baseline. The human ruled this guard on 2026-11-09 (pmatos/funk#174): a check
that counts instructions, fails a PR more than about 10% over a baseline
recorded on `main`, and asks for no speed work yet.

CI is the authority. The baseline comes from CI on `ubuntu-26.04`, and only a
run in CI can fail. Counts depend on the host's glibc and valgrind, so elsewhere
the hook prints the same table and passes. For this hook, a local pass does not
predict a CI pass.

A PR may raise the baseline only by saying so, with the old and new numbers in
its body; the human's ruling asks for this. The numbers to commit are the
`measured` column of CI's table. There are no absolute targets for each op.
The human ruled on 2026-11-12 that M2 keeps raising the baseline this way
([pmatos/funk#164](https://github.com/pmatos/funk/issues/164#issuecomment-6820504273)).

Rejected: wall time or a CPU-time limit, since both move with the host and its
load; and failing on every host, since no limit holds for every host's glibc
and valgrind.

## The IR and the op registry

An op is generic data, checked through a registry of dialects
(ADR-2026-10-30-1146). There is no closed sum type of core ops: G0, which the
human set on 2026-10-29 (ADR-2026-10-29-2016), rules one out. `monk_ir`'s `Op`
has, in the spec's order, `results`, `name`, `attrs`, `operands`, `succs`,
`regions` and `loc`. The name is a string. Attributes and types are generic
terms, as the text writes them. `loc` is a `LocRef`, not an `Optional`, so no
op exists without a location. Rejected: a decoded op instance stored in each
op, since operand and result types would be held twice and could disagree.

`Item` follows the spec: `func`, `module` for a nested module
(ADR-2026-11-10-1510), and `dialect` for an item of a kind that a dialect
registers (ADR-2026-11-09-1543). A dialect registers such a kind with
`Dialect.item_kind` and an `ItemKindSpec`, whose `check` is the kind's rule;
registration puts the kind under the dialect's prefix and rejects a kind of
the core. A module is the symbol table of its own items.

A sum type such as `Item` is a `__union`, so that `--Werror` rejects a
`match` that misses a case. The human ruled on 2026-11-30 (#1) for Mojo's
unstable `__enum` for this reason; on the 1.3.0 nightly the same declaration
is spelled `__union`. Rejected: the stable `Variant`, which Mojo cannot check
for every case.

A `Dialect` gives `OpSpec`s, one per op name, and `TypeSpec`s. `OpSpec.decode`
takes an op's attributes and the types of its operands and results. It returns
the op's `OpShape`, or raises why the op does not decode. `OpSpec.check` is
the dialect's own rule. `OpSpec.effects`, which every op must give, is its set
of effects; each core op's equals its Lean set (semantics-effects.md,
ADR-2026-11-09-1541). `OpSpec.callee` names the function an op calls, `None`
by default, and `Summaries` gives each function of a table the effects that
a call of it may have (ADR-2026-11-09-1541).
`TypeSpec.check` says whether a type decodes and whether it
is valid. Registering rejects an op name that is not a word or is already
registered, and a failed registration changes nothing (ADR-2026-10-30-1146).

Mojo has no trait objects, so each spec is a struct of thin function pointers,
one per question that funk's trait asked, and each is given the op's name, so
one family's file serves each of its ops; a default method becomes a default
function that a `with_*` builder replaces (ADR-2026-11-30-1717). Rejected: a
closed union of every op, since a new dialect would then change the IR.

No per-op code exists outside the dialect. The parser reads the one grammar,
then decodes each op and type through the registry. A failure there is a parse
error. The printer writes every op the same way. The verifier looks up operand
types and calls the same `decode`. So an op that a builder or a pass made
ill-typed is a validation error. Checks such as an op's operand count live in
each op's `decode`. An op that the registry lacks is a parse error in `monk`,
and corpus texts use only registered ops (ADR-2026-10-30-1146). Types are terms,
not interned: a type term has one spelling, so comparing terms compares types.

Generic code must not know the ops of any dialect (ADR-2026-11-03-0600). In
Mojo, that is all of `src/monk_ir/` except `dialects/` and the module
generator, `generate/`. Code that builds, lowers or runs one dialect's
programs may name its ops. That covers the dialect's files, the generator, the
x86-64 backend, `monk`'s command line and the tests. `tests/mojo/test_g0.mojo`
keeps this line in `mojo-test`. A word that names a core op counts as a core
word in generic code, whatever else it means (ADR-2026-11-03-0600), but for
`const` and `global`, a global's flag and kind, which the check leaves out as
the human ruled on 2026-11-20 (#49 Q4).

The core dialect is `dialects/core/`. Its types are in `types.mojo`, and each
op family has a file of its own, registered in `dialects/core/dialect.mojo`.
The second dialect in tree, `gpu`, is `dialects/gpu.mojo`. `in_tree`, in
`dialects/in_tree.mojo`, registers both, and `monk`, the corpus tests and
the fuzz checks read it (ADR-2026-11-09-1545; semantics-m1-dialects.md). A new
dialect gives its `OpSpec`s and `TypeSpec`s and registers. The IR, parser,
printer and verifier then do not change; the test dialect in
`tests/mojo/test_toy.mojo` shows it.

### Dialect prefixes

Every dialect but the core writes its ops, types and attributes as `name.word`,
and test dialects are named `toy` (ADR-2026-11-09-1543). The registry routes by
that prefix (ADR-2026-10-30-1146). `word_dialect` in `ir/names.mojo` gives the
part of a word before its first `.`, so `toy.a.b` names `toy`, and a bare word
is the core's, the dialect named by `NAME` in `dialects/core/dialect.mojo`.

A dialect's name is a word with no `.` (`DIALECT_NAME_NOT_A_PREFIX`).
Registering rejects an op that is not written under its dialect's name
(`OP_OUTSIDE_DIALECT`), so a core op is bare and a `toy` op is `toy.` and a
word, and one flat map from op names finds each op's dialect.
`Registry.check_type` asks only the `TypeSpec`s of the dialect that a type's
head word names, so no dialect can claim another's type, and a type of an
unregistered dialect does not decode. Rejected: a `TypeSpec` that lists the
head words it decodes, since the core's `iN` is an infinite family; and a map
per dialect, looked up after the prefix, since the flat map gives the same
answer with one hash per op on monk's hot path.

A dialect declares the dialects it depends on with `Dialect.depends_on`: the
dialects whose types its ops may take. Registering rejects a dependency that
is not registered yet (`MISSING_DEPENDENCY`), so dependencies form no cycle,
and `Registry.dependencies` gives them back. The core depends on nothing, and
the test dialects depend on the core. A module names its dialect set
([text-format.md](text-format.md#the-dialect-set)), which is to use the
dependencies. Nothing yet checks that a dialect's ops take only types of the
dialects it depends on, or that a module's dialect set holds what its dialects
depend on (ADR-2026-10-30-1146). The rest of the design is in
semantics-m1-design.md.

### Nesting

koan has no nesting limit, and every tool handles any depth on a small stack:
the human ruled so on 2026-10-30 (pmatos/funk#36, ADR-2026-10-30-1549). In
`monk_ir`, nothing recurses once per level of nesting. Each level costs
constant native stack, and the path from the root lives in a `List` on the
heap. Rejected: growing the stack, with a new thread every N levels, which in
funk needed a crate or unsafe code; and a large reserved stack, since it moves
the overflow deeper but keeps it, and a library caller does not get it.

A Mojo type cannot hold itself, so `Attr` keeps its tree as one list of nodes,
a function's `Body` keeps its nested regions in one list, `inner`, and a
`Module` its nested modules in another, `nested`, each indexed from its owner
(ADR-2026-11-30-1649). `Body.parts()` walks a body depth first; a `Part` is a
region, a block or an op. The human ruled on 2026-11-30 (#1) that trees live in
arenas. Rejected: one arena for the whole module, since attributes and types
are built and compared away from any module.

The lexer gives one token at a time. The grammar reads no item, region or
attribute argument by a recursive call: what is still open waits on a stack
(`text/grammar.mojo`). When the grammar fails, the rest of the text is still
read, and an error in its characters or tokens wins
([rust-ir-and-tools-monk.md](rust-ir-and-tools-monk.md#report-format)).

`monk` runs on its main thread, with no large reserved stack. A panic exits
with status 2. `tests/mojo/test_deep.mojo` parses, prints, verifies, clones,
compares and drops a million levels of attributes, of regions and of items,
and passes built as a binary under `ulimit -s 256`. Mojo's standard library
starts no thread of a given stack size, so the test runs on the main thread,
where funk's ran on 256 KiB threads. `tests/mojo/test_monk_deep.mojo` checks
that `monk verify` and `monk fmt` give their verdicts on files a million
levels deep with a 1 MiB stack.

A walk that recurses once per level is a bug anywhere. The same holds for
calls: the pass that summarizes each function's effects walks the call graph
with its path on the heap, so a long chain of calls takes no stack per call
(ADR-2026-11-09-1541). Memory bounds depth, not the stack. The canonical text
of nested regions grows with the square of their depth, so `monk fmt` streams
it ([rust-ir-and-tools-monk.md](rust-ir-and-tools-monk.md#monk-fmt)).

### Constants near a width's limit

A core `const` must fit its type, and a width goes up to 16,777,215 bits
(ADR-2026-10-29-2007). `monk_ir` holds a constant as its decimal spelling,
in an `Integer`, since Mojo's builtin takes the name `Int`.
`Integer.fits_signed` decides most digit counts from bounds on log2(10). When
the count does not decide, it computes `2^(w-1)` in decimal and compares it
with the magnitude, digit count first, then digit by digit: below fits, equal
fits only when negative, above does not. The digits are never converted to
binary, which was quadratic: minutes per constant (pmatos/funk#37).
`Nat.from_decimal` stays quadratic, so nothing on the path that checks a
constant may use it.

`2^k` is built by squaring and doubling, in base-10^5 limbs, in
`src/monk_ir/ir/decimal.mojo`. Mojo has no thread-local storage, so monk
builds the power each time, where funk kept the last one. Squaring uses an NTT
over `2^64 - 2^32 + 1`, in `ir/ntt.mojo`, with no unsafe code. Every `UInt32`
width is exact, and a panic guards the bound. Correctness rests on tests
against the quadratic code and on the coefficient bound. A change of base must
recheck that bound. Rejected: Karatsuba, about 50 times the work at half a
million limbs, too slow for a test; and a big-integer package, the first
dependency for under 200 lines of code.

## Unsafe code

Unsafe Mojo is allowed only in `src/monk_sys/libc.mojo`, the one module that
wraps libc (ADR-2026-11-03-0808). There, `external_call` and a buffer's
`unsafe_ptr` are allowed, and each `external_call` has a comment that starts
with `# Safe:` on the lines just above it, saying why the call is safe.
Everywhere else in `src/` and `tests/`, the `mojo-unsafe` hook,
`scripts/check_mojo_code.py unsafe`, rejects every word that names unsafe
code: any word holding `unsafe`, the any and untracked origins,
`external_call`, MLIR, `rebind` and manual allocation. The rest of monk calls
libc through `libc.mojo`'s functions.

The human ruled on 2026-11-30 (#1) that monk gets a check that rejects unsafe
pointer use, and that it allows `external_call` only in one module that wraps
libc, with a comment on every call. Rejected: banning `external_call`. The
check catches careless or well-meaning changes, and review of the diff is the
defence against a deliberately disguised one. Another allowed word or module,
or a looser rule, needs a human ruling, and its PR edits ADR-2026-11-03-0808
in place.

This is weaker than funk's rule. funk forbade unsafe code across its
workspace, and the human ruled on 2026-11-03 (pmatos/funk#117) that any unsafe
Rust needs a Verus proof with a listed trusted base. Mojo has no Verus, and #1
lists this among the guarantees that weaken. On 2026-11-09 the human ruled
(pmatos/funk#168, option 2) to drop funk's one verified crate, keep the rule
and tag the tooling (ADR-2026-11-09-1603): funk's Verus tooling and its pin
wait at funk's tag `verus-tooling-m0`, commit `0f070ff`, as a record; they do
not apply to Mojo. Nor is it checked how much of Rust's memory safety Mojo's ownership
rules give (#1).

## Other tools

[testing-and-harness-explorer.md](testing-and-harness-explorer.md#the-koan-explorer) describes
the koan explorer. Its native runs keep the harness's data limit.
