# What the corpus texts test

This page lists the texts of the koan test corpus,
[`tests/koan/`](../../tests/koan/README.md), family by family, in the order
their tickets added them, and says what each one tests. The corpus README
says how a text and its tests are written. Each text's sidecar says the
same in more detail. Paths are relative to `tests/koan/`, but for those of
the harness, under `scripts/harness/`.

The texts use `const`, `add`, `sub` and `mul` with their flags `nuw` and
`nsw`, `freeze` and `ret`, but for must-reject texts that name an op or a
flag that koan does not have. `add-iN`, `sub-iN` and `mul-iN` run each op
with each set of flags on every pair of boundary bit patterns,
`poison-iN` how poison propagates through them, and `freeze-iN` `freeze`
of values and of poison, at `i1`, `i7`, `i8`, `i16`, `i32`, `i33` and
`i64`; `reject/arith.toml` holds the texts of these ops that do not
decode (pmatos/funk#14).

The texts of pmatos/funk#15 also use `and`, `or`, `xor`, `shl`, `lshr` and `ashr`.
`bitwise-iN` runs `and`, `or` and `xor` on every pair of boundary bit
patterns; `shift-iN` shifts each boundary bit pattern with `shl`, `lshr`
and `ashr` by 0, 1, `N - 1`, `N`, `N + 1` and the boundary bit patterns;
and `poison-bitwise-iN` passes poison to each of the six ops as either
operand; all at the same seven widths. `freeze-xor-i64` runs `xor %f, %f`
on a frozen poison. `reject/bitwise.toml` and `reject/shift.toml` hold
the texts of these ops that do not decode.

The texts also use `zext`, `sext` and `trunc` (pmatos/funk#17). `zext.koan`,
`sext.koan` and `trunc.koan` run each width change at every valid pair of
`i1`, `i8`, `i16`, `i32` and `i64`, on the boundary bit patterns of its
operand; `zext-i7`, `zext-i33` and their `sext` and `trunc` twins run
them to and from `i7` and `i33`, and `zext-poison`, `sext-poison` and
`trunc-poison` on a poison operand. `reject/width.toml` holds their texts
that do not decode or do not validate.

The texts of pmatos/funk#18 use `sdiv` and `udiv`, each with and without `exact`,
`srem` and `urem`. `div-iN` runs them on every pair of boundary bit
patterns at the seven widths above; a pair that is UB in the spec, and
every pair at `i7` and `i33`, is an interpreter-only test, and at the
other widths each defined pair of `exact` also has an interpreter-only
twin. `div-i8-ax` tests the `i8` lowering, which divides through `%ax`,
on its own. `poison-div-iN` passes poison to each of them as either
operand and as both, at the seven widths. pmatos/funk#18's differential test with
a frozen divisor that can be zero is invalid, so it is not in this
corpus: it is in the fixture corpus `scripts/harness/fixtures/invalid/`,
and `scripts/check-harness.sh` checks that the harness reports it
invalid because `the set holds UB (sdiv by zero)`
([testing-and-harness.md](../decisions/testing-and-harness.md#the-invalid-verdict-is-itself-tested)).
`reject/div.toml` holds the texts of these ops that do not decode.

The texts of pmatos/funk#16 also use `icmp` and `select`. `icmp-iN` runs `icmp`
with each of its ten predicates, and `select-iN` runs `select` with each
condition, on every pair of boundary bit patterns; `poison-compare-iN`
gives `icmp` a poison operand on either side, and `select` a poison
condition and a poison value, chosen and not chosen; all at the same
seven widths. `select-and` shows that `select %c, %x, false` may not
become `and %c, %x` where `%x` may be poison, and that
`and %c, %g` with `%g = freeze %x` may. `reject/compare.toml` holds the
texts of these ops that do not decode.

The texts of pmatos/funk#19 also use `br` and `cond_br`, which pass values to block
arguments. `branch-iN` passes each boundary bit pattern through `br`, and
every pair of them through `cond_br` with each condition; `loop-iN` runs
loops: the loop of the spec's `@sum`, an iterative factorial and Euclid's
gcd; `permute-iN` passes block arguments that swap and rotate each other
round a loop; and `poison-branch-iN` passes poison to block arguments,
where it arrives as poison, and branches on poison, which is UB; all at
the same seven widths. `sum` runs the spec's `@sum` itself, and `fuel`
runs loops that never end, which run out of fuel at the budget that each
test sets. `select-cond-br` shows that `select %c, %x, %y` may not become
a `cond_br` on `%c` where `%c` may be poison, and that a `cond_br` on
`freeze %c` may. `reject/branch.toml` holds the texts of these ops that
do not decode, and `reject/validation-branch.toml` those that break a
rule of validation that they bring into play: of successors and their
block arguments, terminators, dominance and reachability.

The texts of pmatos/funk#20 also use `call`. `call-iN` passes each boundary bit
pattern through a call, as an argument and as its result, and every
pair of them to a callee that subtracts; `recursion-iN` runs a recursive
factorial and Fibonacci, and even and odd, which call each other; and
`poison-call-iN` passes poison to a callee and returns it from one, and
calls a callee that hits UB, which is UB of its caller; all at the same
seven widths. A run that never ends is interpreter-only, since a
differential test that runs out of fuel is invalid. A differential test
recurses as deep as native code's stack allows; koan has no depth limit
of its own (ADR-2026-10-30-1549). A recursive run's stack follows
`ulimit -s`, 8 MiB by default
([x86-64-backend-executable.md](../decisions/x86-64-backend-executable.md#the-runs-stack)).
`recursion-i8`, `recursion-i64` and `recursion-i128` recurse up to 100,000 calls on it,
and their sidecars give the figures. A deeper run reports that it ran
out of stack, and the harness reports its test invalid, not a mismatch
([testing-and-harness.md](../decisions/testing-and-harness.md#a-run-that-outgrows-its-stack)):
`scripts/harness/fixtures/out-of-stack/` checks
that verdict.
`call-args` passes seven and eight arguments of mixed widths, some on
the stack;
`call-results` calls functions with no result and with one, and
`call-several` with several; `call-symbols` calls
`@"1"` and runs it by that name; `sum` runs the spec's `@sum10`, which
calls `@sum`; and `fuel-call` runs recursion that never ends out of
fuel at the budget that each test sets. `reject/call.toml` holds the
texts of `call` that do not decode, and `reject/validation-call.toml`
those that break its rules of validation: an unknown callee, and
arguments or results that do not match the callee's signature.

The texts of pmatos/funk#21 run every op but division at `i128`, on the boundary
bit patterns and on values that cross the 64-bit boundary, such as
`2^64 - 1`, `2^64`, `-2^64` and a value whose halves differ.
`add-i128`, `sub-i128` and `mul-i128` run each op with each set of
flags, and add pairs that carry or borrow out of the low half, and
products whose high half comes from the cross products. `bitwise-i128`,
`icmp-eq-i128`, `icmp-signed-i128`, `icmp-unsigned-i128` and
`select-i128` add values whose halves differ, or whose low halves
compare the other way from their high halves. `shl-i128`, `lshr-i128`
and `ashr-i128` shift by 63, 64, 65 and 127, and by 128 or more, which
gives poison. `zext-i128`, `sext-i128` and `trunc-i128` change widths
to and from `i1`, `i8`, `i16`, `i32` and `i64`. `freeze-i128` freezes
values and poison, and `freeze-xor-i128` runs `xor %f, %f` on a frozen
poison, declared as its one result `0` with a witness. `branch-i128`,
`permute-i128` and `loop-i128` pass `i128` block arguments, and
`call-i128`, `call-args-i128` and `recursion-i128` pass and return
`i128`s across calls, in register pairs and on the stack, in each layout
of [x86-64-backend-abi.md](../decisions/x86-64-backend-abi.md#arguments).
`tracer-i128` states what `koan-ref` gives for
`const`, `add` and `ret` at `i128`, and repeats each run with a defined
result as a differential test.

The texts of pmatos/funk#31 return several values natively, as
[ADR-2026-10-30-1232](../adrs/2026-10-30-1232-monk-function-abi.md)
lays them out: one or two in registers, more in a result area that the
caller provides. `several-iN` returns no value, two, three and eight,
passes the results of one call on to others, recurses directly and
mutually returning several values, returns poison in one value and
defined values in the others, and hits UB and runs out of fuel in a
callee that returns several values, at the same seven widths; at `i7`
and `i33` every test is interpreter-only. `several-mixed` returns
results of mixed widths and calls with six or more arguments whose
results go in memory, so that some arguments go on the stack.
`results` and `call-several` were interpreter-only before pmatos/funk#31 and are
differential now.

The texts of pmatos/funk#21 that came after pmatos/funk#31 return an `i128` among several
results, which goes in the result area at an offset that is a multiple
of 16, low half first. `several-i128` returns an `i128` first, in the
middle, last, and twice, among narrower results, poison in an `i128`
next to defined results and the reverse, and a frozen value twice.
`several-pairs-i128` returns an `i128` next to an `i64` in either order,
and two `i128`s, passes an `i128` result on to other calls, and hits UB
and runs out of fuel in callees that return `i128`s among other results.
`several-args-i128` passes `i128` arguments to calls whose results go in
memory, so that the area's address takes `%rdi` and some of them go on
the stack, and recurses 20 deep returning two `i128`s around an `i64`.

The texts of pmatos/funk#22 divide at `i128`, which native code does through a
runtime helper
([x86-64-backend-lowering.md](../decisions/x86-64-backend-lowering.md#division-at-i128)).
`div-sdiv-i128`, `div-udiv-i128`, `div-srem-i128` and `div-urem-i128`
run each op on every pair of 13 values of both signs, below and above
`2^64` and near the signed minimum; a pair that is UB in the spec is an
interpreter-only test. `div-sdiv-exact-i128` and `div-udiv-exact-i128`
run `exact` on pairs that divide exactly and pairs that do not, each
with an interpreter-only twin. `poison-div-i128` passes poison to each
op as either operand and as both. `div-calls-i128` returns quotients
and remainders among several results and passes them across calls, and
`div-symbol-i128` names functions after the helper's routines
([x86-64-backend-lowering.md](../decisions/x86-64-backend-lowering.md#division-at-i128)).

The texts of pmatos/funk#23 fill the cells of the coverage matrix that had no
test. `branch-no-args` runs `br` to blocks that take no arguments, as a
differential test. The interpreter-only tests at the end of `add-i128`,
`sub-i128`, `mul-i128`, `bitwise-i128`, the three `icmp-*-i128`,
`select-i128`, `branch-i128`, `zext-i128`, `sext-i128` and `trunc-i128`
state what `koan-ref` gives at `i128`, and those at the end of
`freeze-i1` to `freeze-i64` what it gives for `freeze` on each choice,
as `freeze-i7` does. `zext-i7`, `sext-i7`, `trunc-i7` and their `i33`
twins also change widths to and from `i128`.

The texts of pmatos/funk#122 also use `poison`, the constant whose result is poison
([ADR-2026-10-29-2006](../adrs/2026-10-29-2006-poison-and-freeze.md)).
Until then koan had no poison constant, and a text made poison with an op
whose rule gives it, such as `add nsw` on the signed maximum.
`poison-op-iN` returns it, alone and beside a value, adds it, compares
it with itself, which is poison, selects it on either arm, passes it to
a callee that ignores it, freezes it, and branches on it and divides by
it, which is UB, at `i1`, `i7`, `i8`, `i16`, `i32`, `i33`, `i64` and
`i128`. At the backend's widths the
differential tests run it as native code, which gives zero for it, and
the interpreter-only tests that fill its cells observe the poison
([testing-and-harness-corpus.md](../decisions/testing-and-harness-corpus.md#the-cells-of-poison)).
`reject/poison.toml` holds its texts that do not decode.

The tests of pmatos/funk#123 pass `poison` as an argument. `poison-arg-iN` runs
arithmetic, bitwise ops, shifts, `icmp`, `select`, width changes,
division, `br`, `cond_br`, a loop, calls, a recursion, several results
and `freeze` on poison arguments, at the eight widths above.

The texts of pmatos/funk#228 also use `unreachable`, the terminator that is
immediate UB when a run reaches it (ADR-2026-11-09-1548).
`unreachable` guards a value at each width of the backend, with the
trap after the block that returns and before it, and its differential
tests take the branch that passes it by, while its interpreter-only
tests reach it. It also holds a function whose last call never returns,
which runs out of fuel without reaching `unreachable`, and a caller of a
function that is all `unreachable`, which is UB of the caller.
`reject/unreachable.toml` holds its texts that do not decode or do not
validate: with an attribute, an operand, a result or a successor, with
an op after it, and with a block that only its place could reach.

The texts of pmatos/funk#229's second stage hold the float types
([ADR-2026-11-09-1549](../adrs/2026-11-09-1549-floating-point-is-strict-ieee-over-generic-formats.md),
[ADR-2026-11-11-0951](../adrs/2026-11-11-0951-a-float-type-is-written-by-its-alias-or-as-float-e-m.md)).
`float-types` passes values of each alias, of formats written
`float(e, m)`, the smallest, `float(2, 1)`, and the widest among them, as
parameters, block arguments, call arguments and results.
`reject/float-types.toml` holds its texts that do not decode, such as
`float(8, 23)`, which is written `f32`, or do not validate, such as
`float(1, 1)`, and ops that take integers at a float type.

The texts of pmatos/funk#229's third stage also use float constants and `fcmp`
([ADR-2026-11-11-1438](../adrs/2026-11-11-1438-a-float-constant-is-its-shortest-decimal-or-its-bits-in-hexadecimal.md),
[ADR-2026-11-09-1549](../adrs/2026-11-09-1549-floating-point-is-strict-ieee-over-generic-formats.md)).
A float is spelled as its shortest decimal, as `1.0`, or as its bits in
hexadecimal, as `0x7fc00000`.
`fcmp-ordered-T` runs each of the seven ordered predicates, and
`fcmp-unordered-T` each of the seven unordered ones, at `T`, one of `f16`,
`bf16`, `f32`, `f64` and `f128`, on pairs of hard values: 1 and 2 in both orders, `-0` and `+0`,
the smallest subnormals against a zero, the largest finite values against
the infinities, and NaNs, quiet and signalling, with a payload and with the
sign set, against numbers, infinities, zeros and each other; and on poison
operands. `fconst-T` returns constants of `T`, each NaN's payload and sign
included, and compares a NaN constant with itself. Both are differential
at `f32` and `f64`, which the backend lowers, and interpreter-only at the
other formats, where `scripts/harness/float_ref.py` computed the expected
results apart from Lean; a few interpreter-only tests at `f32` and `f64`
check `koan-ref` against it too. `float-calls` passes `f32` and `f64` to
and from functions as System V does
([x86-64-backend-abi.md](../decisions/x86-64-backend-abi.md#floats-in-sse-registers)):
past the eight SSE registers onto the stack, back in `%xmm0` and `%xmm1`
or in the result area, mixed with integers and an `i128`, through block
arguments, and chosen by an `fcmp`. `float-values-T` passes values of `T`
through `br` and `cond_br` and back from calls with one result and with
several, for the cells of passed and returned values at each format;
it is differential at `f32` and `f64` and interpreter-only at every
format. `float-types` now has interpreter-only tests that pass values of
every format, poison among them.
`reject/float-ops.toml` holds the float constants and `fcmp` texts that
do not decode.

The texts of `ptr` values, the pointer offset `ptradd` and the memory ops
`alloca`, `load` and `store` (pmatos/funk#231) are listed in
[texts-pointers.md](texts-pointers.md).

The texts of the float arithmetic, the remainders and the conversions,
from pmatos/funk#229's fourth stage on, are listed in
[texts-floats.md](texts-floats.md).

The texts of aggregates' layouts and the field address `fieldaddr`
(pmatos/funk#236) are listed in [texts-aggregates.md](texts-aggregates.md).

The texts of the copies, moves and sets `memcpy`, `memmove` and `memset`
(pmatos/funk#234) are listed in [texts-memops.md](texts-memops.md).

The texts of the ops that turn pointers into integers and back,
`ptr_expose` and `ptr_from_int` (pmatos/funk#232), are listed in
[texts-addresses.md](texts-addresses.md).

The texts of globals and `globaladdr` (#49), and of `funcaddr` (#48),
are listed in [texts-globals.md](texts-globals.md).

The texts of the gpu dialect (pmatos/funk#212) are listed in
[texts-gpu.md](texts-gpu.md).

The texts of #51's first stage test a function's signature: the
extension markers `sext` and `zext` after a parameter's or a result's
type, and `...` at the end of the parameters. `signatures` runs functions
whose narrow integer parameters and results carry markers, and a call
between them, since a marker changes no run. `reject/signatures.toml`
holds a marker on `i32`, `i64`, `f32` and `ptr`, a marker that is not
`sext` or `zext`, two markers, a variadic function, and the parse errors of
attributes or `...` where only a func's signature may hold them.

The texts of #51's second stage test external declarations, the
functions that monk did not compile: an item of kind `extern` whose header
is a function's and whose body is empty. `externs` declares functions with
and without results, with markers and with `...`, one in a nested module,
beside a function that runs, since a declaration changes no run.
`reject/extern.toml` holds a body that is not empty, attributes after a
`)` with no results, a parameter named twice, a type that does not
decode, a marker that the core does not allow, an invalid type, a memory
that the layout does not declare, a symbol named twice, and a call to a
declaration, which waits for #51's third stage.

The texts of #54 test the proper tail calls `tail_call` and
`tail_call_indirect`. `tail-call-native` runs differentially: it sums
100,000 numbers by tail recursion, tail calls a function with no results,
picks its callee through `funcaddr`, passes two stack arguments, agrees
on a marked result, and takes an `i128` and a result area in memory.
`tail-call` is its interpreter-only twin for the must-accept cases the
backend cannot build, an `i192` and an `f128`, and for the UB picks.
`reject/tail-call.toml` holds a callee that names no function or an
external declaration, operands or results that do not match the callee's,
a tail call that defines a value or does not end its block, and indirect
tail calls whose stated parameters or first operand do not decode.

The texts of #53 test aggregates passed by value. `byval-sret-native` runs
differentially: copies in registers and in memory, a mixed SSE and INTEGER
pair, a 6-byte aggregate, an `sret` result through a tail call and in a
loop, a `byval` callee picked by `call_indirect`, and a callee's store to
its copy that the caller must not see. `byval-sret` is its interpreter-only
twin for a layout of 16-bit units, which the backend does not pass by
value, and for calls of declarations with `byval` arguments and `sret`
results at a scripted world, with callbacks to a `byval` and an `sret`
function. `reject/aggregate-markers.toml` holds the markers that
validation rejects.
