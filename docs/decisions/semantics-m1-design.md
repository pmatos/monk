# Current decisions: semantics, the M1 design

This page continues semantics.md. It says what the ADRs decide about the meaning
of koan in M1. It is the record: when this page and an ADR disagree, the page
wins, and the ADR is fixed or deleted (ADR-2026-11-09-1610).

These are decided designs, and the spec and the tools implement only some of
them yet: `ptr` has values (ADR-2026-11-09-1542), and its ops so far are
`ptradd` (ADR-2026-11-13-0251), `alloca` (ADR-2026-11-14-0915), `load`
and `store` (ADR-2026-11-14-2316), `memcpy`, `memmove` and `memset`
(ADR-2026-11-18-2131), and `ptr_expose` and `ptr_from_int` in the spec,
`koan-ref`, monk's IR and the corpus (ADR-2026-11-09-1542; pmatos/funk#232,
semantics-m1-addresses.md). M0 has no
global data (ADR-2026-11-09-1546). `monk`, `koan-ref fmt`, `koan-ref
validate` and `koan-ref run` read the core and the second dialect, `gpu`
(ADR-2026-11-09-1545; semantics-m1-dialects.md). Each M1 feature goes through every layer
(ADR-2026-11-09-1548). semantics.md says what holds in the spec and the tools
today. process.md says what M1 covers. semantics-m1-trace.md says what a run
shows and how the world answers it, and semantics-m1-dialects.md says how
dialects, levels and the second dialect work in M1.

## Memory

[semantics-m1-memory.md](semantics-m1-memory.md) says what holds for M1's
memory: the memory model, its pointers and their ops, and the memories of a
run. [semantics-m1-stack.md](semantics-m1-stack.md) says what holds for
stack allocation.

## Globals

[semantics-m1-globals.md](semantics-m1-globals.md) says what holds for
globals: the item, its text and validation, and the allocations a run starts
with.

## External declarations

An external declaration gives a symbol and a signature, and no body. A call to
it is an observable event (ADR-2026-11-09-1547).

Its signature may end in `...`. A call to it then passes extra arguments after
the fixed ones. Defining a variadic koan function stays out of M1
(ADR-2026-11-09-1547, ADR-2026-11-09-1548).

An integer parameter or result narrower than 32 bits may carry `sext` or `zext`.
That holds in a declaration and in a function's own signature
(ADR-2026-11-09-1547):

- A marked parameter is extended by the caller, and the callee may rely on it.
- A marked result is extended by the callee, and the caller may rely on it.
- With no marker, nothing is guaranteed, and neither side may rely on the upper
  bits.

The verifier rejects a marker on a type that is not an integer narrower than 32
bits. Frontends set the markers to match the C ABI (ADR-2026-11-09-1547). The
human ruled this on 2026-11-09, on pmatos/funk#209, and on 2026-11-11, on pmatos/funk#251, that an
unmarked `i1` promises nothing either
([x86-64-backend-abi.md](x86-64-backend-abi.md#the-unmarked-i1-result)). Rejected: markers
required on every narrow parameter, noisy for every caller that is not C.

## Calls and terminators

An op gives a pointer to a function from its symbol. A call through a pointer
states the callee's signature. Calling through a pointer whose target has
another signature is UB (ADR-2026-11-09-1548).

`unreachable` is a terminator that is immediate UB when reached
(ADR-2026-11-09-1548).

A proper tail call is an explicit terminator, `tail_call @f args`, with an
indirect form. It ends a block, calls the callee and returns the callee's
results as the caller's own. Only marked calls are proper. A `call` followed by
`ret` is promised nothing (ADR-2026-11-09-1553).

The verifier rejects a tail call unless all of these hold
(ADR-2026-11-09-1553):

- The callee's result types equal the caller's.
- No stack allocation of the caller is passed to the callee or reachable from
  its arguments.
- The target's calling convention lets the callee reuse the caller's frame.
  Under System V on x86-64, the callee's stack arguments must fit in the
  caller's incoming stack-argument area.

The spec gives each run a frame depth, its first measure of space. Frame depth
is the number of calls that have not returned. A tail call replaces the caller's
frame instead of adding one, so a chain of tail calls keeps the depth of its
first caller. `koan-ref` and every backend keep this promise. A native run checks
it with deep tail recursion in the corpus. A tail call's effects are those of a
call, plus control. If the conditions or the promise meet a blocker in
implementation, ADR-2026-11-09-1553 and this page are edited in place.

In the spec, frame depth is the length of the memories' stack of frames
(`Memories.frames`). The frame effect has a tail form, `MonadFrame.tail`:
it leaves the caller's frame, freeing its stack allocations, and enters the
callee's, so the depth stays (`Memories.exit_enter_frames_length`). The
interpreter runs a tail call by it, at a call's steps. A
tail call names, or picks, only a function of the module, never a
declaration (human ruling of 2026-12-05 on #54, Q3 A). `koan-ref`'s machine runs a
tail call without a waiting caller, and the spec proves that in a module
whose calls are all tail calls no state it stops at has one, nor any
step between, whatever the fuel (`Machine.reaches_noCaller`, `lean/KoanRef/MachineSpace.lean`).
Rejected: a tail call as a call and a return, which grows the stack.

The human placed proper tail calls (#42) in M1 as an explicit marker on
2026-11-09, on pmatos/funk#204, accepted this design the same day, and confirmed it on
2026-11-11, on #42. Rejected: every call in tail position is proper, as in
Scheme. Some cannot reuse the frame under System V, so the promise would fail
silently or force an expensive convention on every call.

## Effects

Each op declares a set of effects, and the spec proves the declaration sound
(ADR-2026-11-09-1541). semantics-effects.md says what holds. Effects on
different memories commute. An external call, an indirect call to an unknown
function and inline assembly without a narrower declaration carry every effect
on every memory that can have escaped to them. Such a block may also read and
write the allocation that a pointer operand points into and every allocation
reachable from it through stored pointers. If a block may write escaped memory,
as such a block may, its pointer operands escape when it runs. The human ruled
on 2026-11-15 (pmatos/funk#309, #52). Passes may rely on a declaration because of its
proof, and each new op costs one soundness proof per effect it leaves out
(ADR-2026-11-09-1541).

Every core op of M0 is pure, may produce poison or may-UB, as its rules already
say. `call` carries its callee's summary (semantics-effects-summaries.md,
ADR-2026-11-09-1541). Each M1 op is classified when it
lands, in its own ticket, by the same rule (ADR-2026-11-09-1541):

- Loads read and may-UB.
- Stores write and may-UB.
- Stack allocation allocates.
- Memory intrinsics read and write.
- Volatile accesses are also observable.
- External calls are observable. Inline assembly is observable only when its
  effect set says so (ADR-2026-11-09-1552).
- `unreachable` and tail calls are control.

The aegraph stays an optimizer view outside the spec. may-UB is the hook that
will cover `assume` (ADR-2026-11-09-1541).

## Memory intrinsics

Three ops copy, move and set memory, over one memory and a length in its units
(ADR-2026-11-09-1551):

- Copy carries each unit across exactly: bits, poison and pointer fragments
  alike. So a copied pointer keeps its provenance. Its source and
  destination must be equal or disjoint: a partial overlap is UB.
- Move does the same and allows overlap.
- A length of 0 is a no-op, whatever the pointers are, a dangling, null or
  poison one included.
- Set writes one unit value into each unit. The value is sized to the memory's
  unit: an `i8` on the default memory, whose unit is an 8-bit byte unless the
  layout says otherwise, and an integer of the unit's width on any other.

Copy and move read the source memory and write the destination. Set writes. All
three may be UB, for out-of-bounds access, unless the length is 0. A frontend lowers a C call to
`memcpy` to the copy op, not to an external call. The naive backend lowers them
to monk's own runtime routines `memcpy`, `memmove` and `memset`, not the C
library's, so a program that only copies, moves or sets memory keeps the
static link without the C library (ADR-2026-11-09-1551). Their symbols are
monk-private, so they never clash with the C library's.

The human ruled these ops on 2026-11-09, on pmatos/funk#220. On 2026-11-11 the human ruled
on pmatos/funk#251 that set writes one unit value, not a byte, and on pmatos/funk#274 that monk's
runtime carries its own routines, in place of the C library's that pmatos/funk#220 named;
pmatos/funk#234 builds them. On 2026-11-18 the human ruled on pmatos/funk#234 that a length of 0 is
a no-op whatever the pointers are (Q1 B), and that a copy onto its own range
is allowed, only a partial overlap being UB (Q2 B), both as in LLVM.
Rejected: calls to external functions with known meanings, which lose
provenance and make every copy an event; a zero length that is an access, as
in C17, which makes the zero-length copies of Rust and C2y frontends UB; and
any shared unit UB, as in C, which would forbid lowering `*a = *b` to the
copy op.

Copy and move are written `memcpy ORDERING %d, %s, %n` and
`memmove ORDERING %d, %s, %n`, destination, source and length in C's order,
with no result (ADR-2026-11-18-2131). Both pointers are of one memory, the
length is a run-time integer of any width, read as unsigned, that counts the
memory's units, and the ordering is always written, `nonatomic` alone valid.
There is no `align(A)` in M1: each access is aligned to one unit. With a
length other than 0, a poison pointer is UB, as for a load. A poison length
runs as some length, chosen as `freeze` chooses bits, so it is UB wherever
some length is, and the op stays in the `propagates` class
(ADR-2026-10-29-2006). The human ruled the poison length on 2026-11-19 on
pmatos/funk#234 (option A), for all three ops; a lowering to LLVM freezes the length
first. Rejected: a poison length always UB, as in LLVM's LangRef, which the
`propagates` class forbids, since with an `i1` length over a one-unit
allocation no length is UB; it would need the class `exception`. The rest of
this paragraph records agent work, not a ruling.

A fill, the set op, is written `memset ORDERING %d, %v, %n` (ADR-2026-11-18-2131), with the
rules of copy for its pointer, length and ordering. Its value `%v` is an
`iV` as wide as a unit of the pointer's memory (pmatos/funk#251). The module's
data-layout rule checks it, as it checks the memories that types name: each
op lists the memory and width pairs it asks (`DialectValidation.opUnits`),
and `SymbolTable.MemoriesIn` asks the layout's entry to agree. A poison value
writes poison units, as a store of poison does. Rejected: checking the width
in the op's own rule, which has no data layout, so every dialect's op rule
would gain one.

The spec has both ops, `Core.Op.memCopy` with a `CopyKind`
(`lean/Koan/Core/MemCopy.lean`), through every layer but native code (stage 2
of pmatos/funk#234), and `memset`, `Core.Op.memSet` (`lean/Koan/Core/MemSet.lean`),
too (stage 3), and native code calls monk's runtime routines (stage 4,
[x86-64-backend-lowering-memory.md](x86-64-backend-lowering-memory.md#copies-moves-and-sets)). The rule takes the length first: 0 does nothing; otherwise a poison
pointer is UB, then a `memcpy` whose ranges partly overlap, then the copy of
units of stage 1 (`lean/Koan/Execution/MemoryCopyLaws.lean`): a load of the
units through the source, then a store of them through the destination, so
a move whose ranges overlap writes what the source held before it began.
Every law of the op comes from the copy of units, through the laws of a
choice in the state layer (`lean/Koan/Execution/MemoryChoiceLaws.lean`), and
joins the core's guarantees through `Core.Op.memCases`, whose statements
gain no hypothesis. The rule of `memset` takes the length first in the same
way, then a poison pointer, then a store of `n` copies of the value's unit;
its laws come from the store's, and `koan-ref` checks the range before it
builds the `n` units (koan-ref-fast-paths.md).

## Aggregates

In M1 aggregates are layouts over memory, not values (ADR-2026-11-09-1550).

A layout is a size, an alignment and a list of fields. Each field is an offset
and a scalar type: an integer, a float or a pointer. An array is a repeated
field. Sizes and offsets count the units of the memory the layout describes.

A layout is an item of the core's kind `aggregate` (ADR-2026-11-16-1546):
`aggregate @pair() memory(0) size(16) align(8) field(0, i64) field(8, ptr) {`
and `}`, with `field(O, T, C)` for a repeated field of `C` elements. A field
takes the units of its type in the layout's memory, aligned as `alloca` aligns
it; a repeated field's elements are rounded up to that alignment, so four `i24`
in memory 0 take 16 units. A valid layout names a declared memory and a
power-of-two alignment, and places each field of an integer, float or pointer
type at a multiple of its alignment, no larger than the layout's, within the
size and apart from every other field. A float takes the units of its bits at
the natural alignment of its size, as pmatos/funk#264 gives them (pmatos/funk#236). The human ruled on 2026-11-16, on pmatos/funk#236: repeated elements
are rounded up to their alignment (Q2 B); the run passes the module's layouts
to every op's rule (Q1 A); and an element index out of range behaves as
`ptradd` (Q3 A).
Rejected: elements spaced by the type's units alone, which misaligns arrays of
`i24` and C's `long double`.

One op computes the address of a field or element from a pointer and a layout:
`fieldaddr` (ADR-2026-11-18-2041), as in `%q: ptr = fieldaddr @pair 1 %p` and
`%e: ptr = fieldaddr @row 0 %p, %k`. It names the layout of its own table and a
field by its number, and moves the pointer by the field's offset plus the
index, read as signed, times the element's step. Like `ptradd` it keeps the
pointer's provenance, is never UB and gives poison only for a poison operand;
an index out of the field's elements is an address, and only an access through
it must be in bounds. Validation requires the layout to be in the pointer's
memory, the field to exist, and an index only on a repeated field. The rule
holds for every record of items the run may give, with no hypothesis: one
without the layout or field moves the pointer by 0. Rejected: the offset and
type written at each use, two parts that must agree with the layout.
Data moves through the scalar loads and stores. No op makes an aggregate value,
or extracts from or inserts into one. Each unit of an aggregate in memory may be
poison, so nothing extra is needed for poison (ADR-2026-11-09-1550).

A parameter may be `byval<layout>` and a result `sret<layout>`, in a function's
own signature and in an external declaration. The x86-64 backend classifies them
by the System V rules from the layout's fields. A variadic call may pass a
`byval` aggregate (ADR-2026-11-09-1550).

Dialects may add value types such as vectors and tensors. First-class aggregate
values in the core may be added later if a frontend needs them
(ADR-2026-11-09-1550).

The human ruled this on 2026-11-09, on pmatos/funk#210. Rejected: first-class aggregate
values with extract and insert ops, as in LLVM, which would bring per-field
poison rules and register lowering of large values into M1 as a second way to
do what memory and multiple results already do.

## Floating point

Floating point is one type family, `float<e,m>`, over every IEEE-shaped format,
with strict IEEE 754 semantics and nondeterministic NaN bits
(ADR-2026-11-09-1549). semantics-floats.md says what the ADRs decide and what
holds today.

## Inline assembly

Inline assembly is an op tagged with its target. It holds a template,
constraints, operands, results, clobbers and an explicit effect set, observable
or not (ADR-2026-11-09-1552).

A module containing inline assembly declares its target in the file. Both
validators must reject a block when its enclosing module omits that declaration
or declares a different target from the block. A device module nested in an
x86-64 host can therefore declare its own target for its blocks. The human
ruled this on 2026-12-03 in [#52](https://github.com/pmatos/monk/issues/52#issuecomment-7379257036).
A caller-supplied target was rejected because it would make the verdict
depend on how the validator was invoked.

The effect set decides whether a block is an event (ADR-2026-11-09-1552):

- With observable, running the block is an event of the trace, as GCC's
  `asm volatile` is.
- Without observable, the block adds no event. Passes may delete, merge or move
  it within its declared reads and writes, as with GCC's plain `asm`. They may
  merge or move it only when no write to the memories it reads comes between,
  a write by the block itself included.

The world answers a block with its results and with writes into memory that its
declared effects allow. `koan-ref` takes the answer from the test's script, as
for external calls. The answer for a block without observable is keyed by the
block, its operands and the contents of the memories it declares it reads, not
by its position in the trace. A block with no narrower declaration reads every
memory that can have escaped to it, and the allocation that a pointer operand
points into with every allocation reachable from it through stored pointers, so
its key covers all of them (ADR-2026-11-09-1552, ADR-2026-11-09-1541).

The human ruled on 2026-12-03 on #52 that the interpreters without a world
represent the possible answers for observable and unobservable assembly.
Each answer must respect the effects. One choice of keyed answers applies
throughout a run, so two evaluations of the same unobservable key agree.
The human rejected a stand-in UB result because it would discard the
block's permitted defined answers.

On 2026-12-03 the human also ruled on #52 that memory refinement requires
matching accesses whenever execution reaches assembly. At each such
instruction the two executions must present corresponding typed operands,
accessible live allocations and their read, write and escape permissions
under a shared allocation renaming. The contents of the declared reads
correspond, and one consistent choice of answers serves repeated keys for
the whole run. Refinement holds at each matching world, and across all
possible worlds under the run's own naming (`Core.asmNoWorld_matched`).
Across all worlds under a partial renaming it is proved only when every
target world has a matching source world; #157 tracks the general case.
Code that cannot reach assembly keeps its unconditional memory-refinement
guarantee. A fixed scripted response retains finite
branching. The union over worlds can include allocations of arbitrarily many
sizes. An unconditional assembly rule would allow the target to write
through a pointer where the source supplied poison and could reach no memory.

M1 brings the spec, the parser, printer and verifier on both sides, and
`koan-ref`. Until M4, the naive backend rejects inline assembly with a diagnostic,
and native runs of such code wait. The C frontend brings constraint handling.
It maps C's `asm` to a block without observable, and `asm volatile` to one with
it (ADR-2026-11-09-1552).

The human ruled inline assembly on 2026-11-09, on pmatos/funk#220. On 2026-11-11 the human
ruled on pmatos/funk#251 that the effect set decides whether a block is an event, and on
pmatos/funk#299 that an unobservable block's answer depends on the memory it reads.
Rejected: the backend emits it in M1, which would pull GCC constraint handling
into the IR milestone. Rejected too: every block is an event, so passes could
never remove a block that only computes; and keying an unobservable block by
the block and its operands alone, which forces a block that reads changing
memory to be marked observable.
