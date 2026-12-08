# Current decisions: generated programs and fuzzing

This page continues [testing-and-harness.md](testing-and-harness.md). It says
what holds today for the programs that a generator writes and for fuzzing. It
is the record: when this page and an ADR disagree, the page wins, and the ADR
is fixed or deleted (ADR-2026-11-09-1610).

## Generated programs

Every pull request runs generated programs on `koan-ref` and as native code
(ADR-2026-11-08-2115). The `koan-random` hook,
`scripts/check-random-programs.sh`, runs seeds 0 to 499, the regression seeds
and 500 random texts for `koan-ref fmt`.

`generate.program` makes a module of the backend's widths and argument vectors,
often at boundary values. Its functions are random, bounded (`bounded.mojo`),
planted to end in UB or out of fuel, or exercise floating point
(`floats.mojo`) and stack memory (`memory.mojo`).
Arguments hold no `poison`, since each one multiplies native runs.

Each generated module also contains a nested GPU kernel. Its sidecar gives
the work-item ID, group ID, group size and group count in three dimensions.
Each query selects an axis, and all twelve coordinates have distinct ranges.
The first result passes through work-group memory allocated in a callee.
The kernel runs on `koan-ref` with its four expected results. Host functions
in the same module still run through the native comparison.

A generated run is judged differently from a corpus test:

- A planted run must end as planted on `koan-ref`. Each kind of UB has a near
  miss, one operand away, whose result the generator states.
- The first bounded function of each program, and half of the others, stay
  defined. A report of UB, poison, a choice or no fuel on their runs fails them.
- Any other run with UB or no fuel in its set is interpreter-only and passes.
  So is one that chooses past 10 bits. `differential.evaluate_generated`
  judges it.
- Otherwise the run is a differential test by the corpus's rules.
- A stuck path fails in every case.

Ordinary runs have 20,000 steps of fuel. Runs of the functions that stay
defined have 1,000,000, and planted fuel runs have 1,000 (ADR-2026-11-08-2115).
The hook also guards against an empty check. In
a run of 200 or more, at least half of the runs without an expected ending must
reach native code.

Rejected: limiting the generator to the backend's widths alone. A planted wrong
`ashr` at `i16` passed 500 such programs, since most values never reached a
`ret` (ADR-2026-11-08-2115).

A false UB in a purely random function goes unnoticed. A second interpreter
would cover it, and that is an open direction call. A change to the generator
changes which program each seed means. Bounded recursion is at most 15 deep per
function, and half of those recursions return their callee's results through a
proper tail call (#54), which the native comparison checks on every seed. Random
functions recurse until they return or fuel stops them.
So a run that returns very deep could outgrow the native stack although the
code is right; if one appears, it is the stack's limit, not a miscompile
([testing-and-harness.md](testing-and-harness.md#a-run-that-outgrows-its-stack)).

### Stack memory

Each generated program has a differential run of `@memory.stack` (#47).
The seed chooses the integer width, the lengths of two stack arrays, the
input and the order of the pointers in the second array. The
first and last integers differ by one bit. The function loads their
addresses from the pointer array, then returns the pair of integers it
reads through them. Both offsets are in bounds and aligned. In a planted
backend bug, `ptradd` reused the base address. On seed 0 the native run
returned `[-127, -127]` where `koan-ref` returned `[-128, -127]`.

The sidecar marks this run as defined. Both tools must also reprint the
exact runnable module byte for byte with `fmt --check`.

### Memory intrinsics

Each program also has `@memory.ops` (`memops.mojo`, #47, pmatos/funk#234).
It sets a 32-byte stack buffer with `memset` and stores its `i64` argument
and a second word whose bytes differ. It then moves one overlapping range
up and another down with `memmove`, copies a range of the first half into
the second with `memcpy`, and sets a short range of the second half. It
returns the buffer as four `i64`s. The seed chooses the offsets, the
lengths, the bytes and each length's width among `i8` to `i64`.

The generator replays the ops on bytes and states the results of one run,
which `koan-ref` must return. A second run is built to stay defined and is
compared with native code. In a planted backend bug, `memmove` always
copied first to last. All 16 of seeds 0 to 15 then failed. On seed 0,
native code returned 8318992936683438080 as the second word, where
`koan-ref` returned 8318998295638011904.

### Pointers as integers

Each program also has `@memory.exposed` (`exposure.mojo`, #47,
pmatos/funk#232). It exposes a stack array of `i8` to `i64` elements with
`ptr_expose`, adds an element's offset to the address and stores its
argument through the pointer that `ptr_from_int` rebuilds. It reads the
argument back through `ptradd`. It then stores the argument with its low bit
flipped through the array's own pointer and reads it back through a pointer
rebuilt from the address, which half the seeds pass through a stack slot
first. No result depends on the address, so the runs make no choice. One
run has stated results and a second, built to stay defined, is compared
with native code. In a planted backend bug, `ptr_from_int` added 4 to the
address. All 16 of seeds 0 to 15 then failed. On seed 0, native code
returned `[-4294967296, 4294967295]` where `koan-ref` returned `[-1, -2]`.

### Conversions between floats and integers

Each program also has `@convert.to_int` and `@convert.from_int`
(`convert.mojo`, #47, pmatos/funk#241). The first takes an `f32` or `f64`
and returns `fptosi` and `fptoui` of it, each at a random width from `i1`
to `i128`, and its bits by `bitcast`. The second takes an integer of a
random width and returns `sitofp` and `uitofp` of it, each to `f32` or
`f64`. Their arguments are special floats, boundary integers and floats
that are whole numbers of quarters near an end of a width's range. A
conversion gives one value or poison, and `bitcast` reads the argument's
own bits, so no run makes a choice and none is built to stay defined.

One run of `@convert.to_int` has the results that the generator computes
from the number it built. Its other runs, one of them on a small number
and three quarters, and the runs of `@convert.from_int` are compared with
native code. In a planted backend bug, the float-to-integer conversions
rounded instead of truncating. All 16 of seeds 0 to 15 then failed. On
seed 0, native code converted 7.75 to `[8, 8]`, where `koan-ref` gave
`[7, 7]`.

### Fast-math flags

Each program also has `@flags.op` (`flags.mojo`, #47, pmatos/funk#242). It
applies one float op of arithmetic, which carries `nnan`, `ninf` or both and
maybe `nsz`, to its `f32` or `f64` parameters. It also compares the first two
with an `fcmp` that carries the same `nnan` and `ninf`. Its first run passes
a NaN or an infinity that a flag forbids as the first argument, so
`koan-ref` must return two poisons. Its other runs are on special floats and
are compared with native code, whose any value refines poison. `nsz` and a
NaN result cost at most 3 bits of the run's budget. Since native code
refines poison with any value, only a bug in `koan-ref` that drops a flag
shows, and only the run with stated results can catch it.

### Function addresses

Each program also has `@functions.table` (`func_table.mojo`, #47, #48). It
stores the addresses of `@functions.first` and `@functions.second`, taken
with `funcaddr`, into a stack table in an order that the seed chooses. It
loads the entry at its argument's low bit, then the other entry, calls each
with `call_indirect` and returns both pointers and both results. Each target
returns its own index. Two runs, one for each low bit, and a run of each
target are built to stay defined. The harness relates each native pointer
to the start of a function of the module, one to one. `koan-ref` does not
name the function (#160), so only the calls' results show a native swap of
the two entries.

In a planted backend bug, each `funcaddr` of a target took the other
target's address. All 32 table runs of seeds 0 to 15 then failed, and
nothing else did. On seed 0, `koan-ref` returned `["ptr(25, 0)",
"ptr(24, 0)", "1", "0"]` and native code two function addresses and
`["0", "1"]`. Before the calls, a table that returned only its two pointers
passed this bug. Measured on that earlier table: `funcaddr` giving the
symbol's address plus 16, and `funcaddr @functions.second` giving the
address of `@functions.first`, each failed all 32 table runs.

### Float functions

Each program also has one or two float functions (`floats.mojo`, pmatos/funk#219), at
`f32` or `f64`. A float function is one block: a chain of one to five ops
that may give a NaN (the arithmetic ops, `fpext` and `fptrunc`), each on the
value before it, so every value reaches `ret`. It may also return an earlier
float and an `fcmp` result. Its arguments are often zeros, infinities, quiet
and signalling NaNs with payloads, and boundary values. It has no fast-math
flag, no integer op on a NaN's bits and no UB, so its runs are compared with
native code by the rules of
[testing-and-harness-floats.md](testing-and-harness-floats.md#how-a-nan-result-is-judged).
Each of their runs reaches native code, so they count towards the share that
the hook's floor asks for.

A second run of `koan-ref` that tries native code's NaNs charges every NaN
choice. A float function has at most two float results and five ops that
may choose a NaN, so it charges at most 2 bits for each, 10 in all, within
the budget of a generated run, since the human ruled on 2026-11-16 that NaN
tries count against the budget (pmatos/funk#219 Q2). Rejected: making a run past the
budget interpreter-only, which would hide a native NaN that no NaN choice
gives.

### Calls to the world

Each seed also writes `program-SEED-world.koan` and its sidecar
(`world.mojo`, #47, #51). Its `@world.exchange` passes the address of a
private stack byte and its `i8` argument to the external declaration
`@world.reply`, then loads the byte. The seed chooses the declaration's
result width, its extension marker, whether it is variadic and takes one
more argument, and whether it is `nocallback`. Each of its two runs carries
a `world` script: the reply and a `store` action that writes a new byte
through the escaped address. On about half the seeds whose declaration is
not `nocallback`, the module also exports `@world.bump`, which adds a
constant to the byte at its pointer argument and returns the byte it read.
Each script then calls it back on the escaped address before it answers, on
about half of the runs with a `store` action on the request that writes the
byte first, so the run returns the reply and the byte the callback found
plus the constant, wrapped to `i8`. The world discards what the callback
returns, so the harness does not check it. `koan-ref` must find that the
script fits the run and return the reply and the byte that the generator
stated. Both tools must accept and reprint the module. A script answers the
call's event but does not state its arguments, and the harness compares
only the returned values, so the seed's marker, variadic and `nocallback`
choices are checked by validation, by the printers and by the script
fitting the run, not by the call's recorded arguments, which a native
comparison would judge. The seed's module draws from its own
stream, apart from its program's and its text's. In a planted bug,
`koan-ref` dropped the actions of each answer and callback request it read.
The 22 runs of seeds 0 to 15 whose answer writes through a `store` action
and the 3 whose callback request does then failed, and nothing else did. On
seed 1, `koan-ref` returned `[16293, 19, 65]`, the argument still in the
byte, where the generator stated `[16293, 36, 65]`; on seed 0, it returned
`[-61, 42]`, the argument 28 plus the constant 14, where the generator
stated `[-61, 119]`, the stored 105 plus 14. In another, `koan-ref` took
every exported function for a private one. The 10 callback runs of seeds 0
to 15, on seeds 0, 6, 7, 9 and 15, then failed, as the script calling a
private function that never escaped, and nothing else did.

On about half the seeds `@world.exchange` calls `@world.reply` through its
address instead (#48, #177): `funcaddr @world.reply`, then a
`call_indirect` whose `params` and `results` are the call's own types,
which runs the external-call rule as the direct call does. That choice is
drawn after the runs, so the scripts, the stated results and every other
line of the module are those of the direct call. In a planted bug, monk's
`funcaddr` again named only definitions, as before #177. The 10 world
modules of seeds 0 to 15 that call through the address, on seeds 3, 4, 5,
6, 8, 9, 10, 11, 12 and 14, then failed, as `monk verify` rejecting what
`koan-ref validate` accepts, and nothing else did.

Volatile accesses are world events (#50, #168), each answered at the
script's cursor. On about half the seeds the store of the argument is
volatile, and the script opens with its empty `answer`. On about half, a
volatile load of the byte comes before the plain one, the function returns
its value third, and the script ends with `answer V`, where V is not the
byte the plain load then finds, which the volatile load leaves in place. On
about half the seeds that export `@world.bump`, the callback's store is
volatile, and its empty `answer` follows the request's actions. These
choices are drawn after the others, so a seed without a volatile access
writes the module and runs it had before. In a planted bug, monk's
validation refused `volatile` on a store. The 7 world modules of seeds 0
to 15 with a volatile store, on seeds 0, 3, 4, 7, 10, 12 and 13, then
failed, as `monk verify` rejecting what `koan-ref validate` accepts, and
nothing else did.

The module has no run compared with native code, and the harness builds
none of its code. The harness judges native code at a scripted world since
#199 ([testing-and-harness-native-worlds.md](testing-and-harness-native-worlds.md)),
with stubs that replay the script and make its callbacks; running this
module there is #47's next step.

### Inline assembly

Each seed also writes `program-SEED-asm.koan` and its sidecar
(`assembly.mojo`, #47, #52). `@asm.entry` runs host blocks on its `i8`
argument: a pure block is answered by a keyed row, an `observable` one by
the next ordered answer, and about half put a `may_ub` block first,
answered by a target exception or, when the run returns, an empty answer.
Each run states the values the blocks give. Every run is interpreter-only,
since the backend rejects `asm`; `asm` inside a callback waits on #197.

### Fresh seeds

Pull requests run fixed seeds, so that a local pass predicts a CI pass. Only a
nightly workflow draws fresh ones. The human ruled this on 2026-11-08, in pmatos/funk#165
(ADR-2026-11-08-2116, ADR-2026-11-05-1408).
`koan-random-nightly` and `koan-fuzz` are hooks of the `manual` stage, and
`.github/workflows/nightly.yml` runs them. In monk,
[#15](https://github.com/pmatos/monk/issues/15) brought back `koan-random`,
`koan-random-nightly` and the nightly workflow, and
[#16](https://github.com/pmatos/monk/issues/16) brought back `koan-fuzz`.

A failure prints the seeds to replay and fails the workflow. Nothing files an
issue. Each failure's seed joins `scripts/harness/regression_seeds.txt`, which
every pull request runs. A seed names a program only for the generator of its
day, so the failing program also joins `tests/koan/` as a test.

Rejected: a fresh seed on each pull request, whose failure could land on an
unrelated pull request (ADR-2026-11-08-2116).

Each seed also creates a mutable global and a constant pointer to a record
inside it. The generator varies the record offset, field offset, element size,
element count and linkage. A function reads a selected element with `fieldaddr`,
writes it, and independently reads it back by byte offset. One run checks the
initialized and stored values against the generator's prediction. A second
argument exercises native comparison. For seed 0, the reference and native
both returned `[9, 121]`. Dropping the global relocation's addend produced
`[8, 9]` in the native run. Omitting the field's index scaling produced
`[2304, 0]`. Both planted changes failed the differential check.

## Fuzzing

The human ruled on 2026-11-30 (pmatos/monk#1) that AFL++ in QEMU mode replaces
`cargo-fuzz`. Mojo has no coverage instrumentation, so libFuzzer cannot drive
it, and AFL++ runs any binary under QEMU. Rejected: a Python mutation fuzzer,
and dropping fuzzing.

The targets are `examples/koan_fuzz_parse.mojo` and `koan_fuzz_verify.mojo`,
the ports of funk's `parse` and `verify`. Each reads the file that AFL++
writes and calls `parse_round_trips` or `verifies_without_panic` of
`monk_ir.fuzz`, which the property tests also call, on the in-tree registry.
A failed check aborts, and the targets do not set `exit_two_on_panic`, so a
panic ends them by a signal. The `koan-fuzz` hook, `scripts/check-fuzz.sh`,
runs each target for 10 minutes. There is no Lean fuzzer: the human ruled that
on 2026-11-08 (pmatos/funk#165).

`scripts/harness/afl.py` builds AFL++ v5.03c and its QEMU backend at pinned
commits, once, into `~/.cache/monk/afl`; distributions' packages leave QEMU
mode out. It builds the backend `afl-qemu-bridge`, QEMU 10.2, since
`afl-qemu-trace`, QEMU 5.2, stops at the first AVX instruction of Mojo's
runtime libraries. QEMU emulates AVX2 but not AVX-512, so the targets are
built for `x86-64-v2` (`MONK_TARGET_CPU`). The bridge turns a guest's death
by SIGILL, SIGSEGV or SIGFPE, a stack overflow among them, into exit status 1,
and only SIGABRT comes through, so `AFL_CRASH_EXITCODE=1` counts that status as a crash. A
target exits with 1 itself only when it cannot read its input.

A run starts from the `.koan` files of `tests/koan/canonical/` and the
inputs that earlier runs kept in `fuzz/corpus/TARGET/`, and keeps its new
ones there. `fuzz/` is ignored by git, as funk's corpus was, so each nightly
run starts from `tests/koan/canonical/`. funk's corpus, 8.6 MB of raw inputs
that AFL++ could read as seeds, stays out of the repository: much of it is
binary, which the text hooks reject. A crash or a hang, an input that runs for
10 s, leaves its input in `fuzz/artifacts/TARGET/`, which the nightly
workflow uploads.

Every input the fuzzers keep goes through `koan-ref fmt`, as do the random texts.
It must print a canonical form or report a parse error at a position. An exit
status alone does not count, since an uncaught exception also exits with 1.
`scripts/harness/fuzz_to_corpus.py` keeps a crash once the bug is fixed: a
rejected text in `tests/koan/reject/fuzz.toml`, a valid module in
`tests/koan/canonical/`.

### Fuzzing the round trip

The round trip is also fuzzed over well-formed modules, a larger set than valid
ones (ADR-2026-10-29-2014). The human decided this in triage on 2026-11-05
(pmatos/funk#146): in Mojo and across languages, with `koan-ref fmt` reprinting each text
without `koan-ref validate` accepting it first.

`generate.wellformed.modules.module` makes them from a valid module of
`generate.valid.module`. `Dialects.CORE` puts regions on core ops, and
`Dialects.CORE_AND_TOY` adds the test op `toy.any`, the only op with string and
applied attributes. `tests/mojo/test_wellformed.mojo` checks both directions
on the first 600 modules of each kind, and that each shape of pmatos/funk#146 is in at
least a tenth of them. `koan-ref fmt --check` must reprint the first 600
core-dialect modules byte for byte, and nothing validates them. `koan-ref`
cannot read string attributes, applied attributes or other dialects, so only
monk fuzzes those, and Lean proves the round trip for every lawful dialect
(`printThenParse`).
