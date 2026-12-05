# Current decisions: semantics, M1 memory

This page continues semantics-m1-design.md with the memory of M1: the memory
model, its pointers, the memories of a run and the core's guarantees with
memory. Stack allocation is on
[semantics-m1-stack.md](semantics-m1-stack.md), and aligned accesses, loads
and stores are on
[semantics-m1-memory-access.md](semantics-m1-memory-access.md). It is the record: when this page and an ADR
disagree, the page wins, and the ADR is fixed or deleted (ADR-2026-11-09-1610).

## Memory

A pointer is an allocation id and an offset. Memory maps each allocation to an
array of abstract units. Each unit is concrete bits, poison or a fragment of a
pointer. Fresh memory holds poison (ADR-2026-11-09-1542).

An access is immediate UB in each of these cases (ADR-2026-11-09-1542):

- it is out of bounds;
- its allocation is freed;
- its pointer has no provenance for that allocation;
- it is misaligned (the human's ruling of 2026-11-11 on pmatos/funk#231, Q4; see
  [aligned accesses](semantics-m1-memory-access.md#aligned-accesses)).

`ptr.expose` turns a pointer into an integer and marks its allocation exposed.
`ptr.from_int` turns an integer back into a pointer, with the provenance of an
exposed allocation that contains the address. No other op converts between
pointers and integers. Optimizations may assume that distinct allocations do
not alias, unless a pointer was exposed and rebuilt from an integer
(ADR-2026-11-09-1542).

The human ruled this memory model on 2026-11-09, on pmatos/funk#206. Rejected: flat,
concrete memory, where pointers are integers. Every allocation's address would
become a choice, which explodes exhaustive runs and blocks most alias
reasoning. Rejected too: logical blocks with no integer casts in M1, so C and
kernel code that casts pointers could not be lowered in M1.

A pointer type names its memory. The core `ptr` is `ptr<0>`, and other memories
are `ptr<N>`. A dialect gives a declared memory its meaning: `gpu`'s
work-group memory is any memory of the data layout, made work-group memory
by the op that allocates there (the human's ruling of 2026-11-16 on pmatos/funk#212;
[semantics-m1-dialects.md](semantics-m1-dialects.md#work-group-memory)).
A pointer moves between memories only through an op that a dialect
provides (ADR-2026-11-09-1542). The
spec and the tools have the pointer types: a value of `ptr<N>` is poison or a
pointer, refined only by itself. Every module has memory 0, so `ptr` is valid
in every module, and `ptr<N>` for `N ≥ 1` is valid when the module's data
layout declares memory `N` (ADR-2026-11-12-1821).

A pointer moves by `ptradd`: `%q: ptr = ptradd %p, %k` takes a `ptr<N>` and
an `iW` of any width, and gives a `ptr<N>` with the same provenance, whose
offset is `%p`'s plus `%k` read as signed, in units of the memory `N`. The
offset never wraps and may leave the allocation; only an access through it
must be in bounds. A poison operand gives poison, it is never UB, and its
effect set is empty. It has no attributes, and any other shape does not
decode (ADR-2026-11-13-0251; `lean/Koan/Core/Pointer.lean`). The backend
lowers it as an addition to an address
([x86-64-backend-lowering-memory.md](x86-64-backend-lowering-memory.md#pointer-offsets)).
A native address wraps at the pointer's width
where the offset does not; the two agree on every access the spec allows,
and `ptr.expose` (pmatos/funk#232) settles which address an offset outside the
pointer's width exposes. Rejected: UB or poison for a result out of its
allocation, as LLVM's `inbounds` gives beyond one past the end, since code
that moves a pointer out of its allocation and back is common.

The module's data layout gives each memory its unit of addressing and its
pointer width. The unit is an 8-bit byte unless the layout says otherwise. Sizes
and offsets in a memory count its units (ADR-2026-11-09-1542). It also gives
each memory its byte order, `little` alone in M1, its pointers' alignment and
whether it is non-integral; [text-format-layout.md](text-format-layout.md)
says what holds for it (ADR-2026-11-12-1821). A run gives each memory its entry,
and an op takes the unit width, byte order and pointer width of the memory it
accesses from that memory's entry, never from the dialect or the op
(ADR-2026-11-13-0906; [semantics-effects.md](semantics-effects.md#soundness)).

A value takes whole units of the memory it is stored in, placed in the
memory's byte order (ADR-2026-11-12-2125). An `iN` takes `ceil(N / U)` units
of `U` bits: a store sets the bits past `N` to zero, and a load ignores them,
so an `i1` loaded from `0xFF` is 1. A `ptr<N>` takes `ceil(P / U)` units,
each a fragment of the pointer with the memory number `N`, where `P` is
memory `N`'s pointer width. Poison takes as many poison units. A load gives
poison from a poison unit, an integer load from a pointer's fragments, and
a `ptr<N>` load from anything but one pointer's fragments of memory `N` in
order, so an integer copy of memory carries no pointer. The encoding laws
take the byte order as a parameter and hold at every order
(`lean/Koan/Memory/EncodeLaws.lean`). The human ruled odd widths, punned
loads and the byte-order parameter on 2026-11-11, on pmatos/funk#231. Rejected: reject
widths that are not a multiple of the unit, so `i1` and `i20` could never be
stored; and immediate UB for a punned load, which makes copying memory as
integers UB.

Only exposed allocations have integer addresses. `koan-ref` assigns them from one
canonical layout: in allocation order, aligned and deterministic. That is one of
the address assignments the spec allows, so exhaustive mode stays finite.
`koan-ref` covers one assignment, not all of them. A test whose observations
depend on an exposed address is interpreter-only, and the harness never compares
raw addresses (ADR-2026-11-09-1542).
[semantics-m1-addresses.md](semantics-m1-addresses.md) says which addresses
an allocation may be given, and what the canonical layout is.

Memory ops carry an `ordering` attribute. M1 accepts only `nonatomic`, so a
concurrency model (S6) needs no format change. Allocations carry a kind: stack,
global, heap through external calls, or function, the address of a function
(the human's ruling of 2026-11-19 on #48, Q1;
[semantics-m1-functions.md](semantics-m1-functions.md)). Managed memory can be
added as another kind later (ADR-2026-11-09-1542). The world may create and free heap
allocations when it answers an external call (ADR-2026-11-09-1540).

Every theorem that relies on `ptr` having no values is restated
(ADR-2026-11-09-1542). Stage 3a of pmatos/funk#231 restated call congruence for a callee
with no pointer parameter, and pmatos/funk#214 proved it for every callee
(`semantics-refinement.md#congruence-in-the-callee`).

An op allocates in a memory for the current call. The allocation is freed when
the call returns. Heap allocation stays a call to an external function such as
`malloc`, with no op of its own (ADR-2026-11-09-1548).

A `volatile` attribute on loads and stores makes the access an event of the
trace. The access cannot be removed, duplicated or reordered with other events
(ADR-2026-11-09-1548).

The human ruled on 2026-12-03 that the set and memory interpreters stop at
either volatile operation with the distinct stand-in UB
`a volatile access has no meaning without a world`. The traced interpreter
checks the pointer before showing an event and executes the access against
the world. The memory-to-trace correspondence excludes this stand-in just as
it excludes the external-call stand-in. The rejected alternative allowed a
world-free load to choose a value and a world-free store to continue.
See the [ruling on #50](https://github.com/pmatos/monk/issues/50#issuecomment-7384822622).

The executable rule checks a volatile access with the ordinary memory
layout and access permissions. A fault is UB before any event. A successful
load takes one scripted value of its result type. It translates a world
pointer back through the ordered handles, and preserves the addressed bytes.
A successful store writes the ordinary scalar or pointer encoding and
consumes one empty answer. Both reject world actions.

A callback world answers a volatile access in the same way, at the same
script cursor as the calls and callbacks around it. The access is an
ordinary phase at its own position, so inside a callback its event appears
in that callback's nested trace. Its word is a plain answer at the access's result
types. A word that names a callback target does not fit a volatile access.
The rejected alternative let the callback world run a volatile access on its
memory rule, which would reach the stand-in UB inside a world.

The per-access rules and their refinement proofs are in
`lean/Koan/Core/VolatileRule.lean` and `VolatileLaws.lean`, and the core
dialect and `koan-ref run --world` install them. The scripted native test
build instruments each volatile access, and the differential harness
witnesses its moves with hardware watchpoints
([testing-and-harness-native-worlds.md](testing-and-harness-native-worlds.md#volatile-moves)).
A test without a world still reaches the world-free stand-in, which is UB,
so only a scripted test runs a volatile access natively.

## The memories of a run

The spec gives one memory of this model, for a unit of any width, in
`lean/Koan/Memory/`, with its accesses and their laws. `alloca`, `load`,
`store` (pmatos/funk#231), `memcpy`, `memmove` and `memset` (pmatos/funk#234), and
`ptr_expose` and `ptr_from_int` (pmatos/funk#232) are the ops that use memory
yet. Memory is a state layer over the way of computing
(ADR-2026-11-10-2350):

- `Memories Mem unit`, in `lean/Koan/Memory/Frames.lean`, holds one memory for
  each memory name, with a unit width per name, and a stack of frames. The
  semantics with memory takes each memory's layout entry and gives the
  memories the units of their entries (`unitsOf lay`). A frame lists the
  stack allocations its call made. The memories also count, per memory,
  the integers turned back into pointers (`semantics-m1-addresses.md`).
- `MonadMemory` gives allocating, freeing, loading, storing, exposing and
  turning an integer back into a pointer on a named memory, each load and
  store with its alignment, and a faulting access,
  misaligned included, is UB. An allocation records its kind and
  its alignment in units, which refinement and the effect obligations
  compare.
  `StateT (Memories Mem unit) m` keeps `m`'s choice and UB and gives the
  memory effect. A stuck path keeps the memories it reached, and a UB path
  shows none. Monad morphisms lift through the layer.
- `MonadFrame.frame`, in `lean/Koan/Execution/Frame.lean`, runs a computation as
  one call. `Func.runOps` runs each callee in a frame, and `Func.run` runs the
  function it starts with in one, so no op runs outside a frame. In the layer a
  frame enters a call, runs it, then frees the frame's allocations. In the set
  monad and the tree of choices a frame is the computation itself.
- A dialect whose ops touch no memory runs in the layer by lifting its rules,
  and its runs with memory are its runs (`Func.memRuns_eq`). Ops that touch
  memory state their semantics in a monad with `MonadMemory`. Progress, fuel
  monotonicity and refinement for them are proved over the layer, and
  `koan-ref` walks the layer over the tree of choices (pmatos/funk#231).
- Runs with memory start from memories that hold the globals of the run's
  table, constant ones in constant blocks that a store faults on
  (semantics-m1-globals.md). Until pmatos/funk#233 builds what a run shows, an observer of a run with memory sees its returned values only.
- A proper tail call replaces its caller's frame, so the caller's stack
  allocations are freed before the callee runs. The tail-call ticket adds a
  second frame operation that leaves the current frame and enters a fresh one
  in its place.

Rejected: thread memory through the interpreter, as fuel is. Every op's
semantics, every dialect and every proof about op semantics would change, for
ops that never touch memory. Rejected too: free a call's stack allocations by
marking each memory's allocation count at the call. The interpreter would have
to enumerate memory names, which may be infinite.

## The core's guarantees

The semantics with memory carries the guarantees for the whole core
dialect, every op that touches memory included (`Core.Op.touchesMemory`).
The statements without memory cover only the code that touches none: those
over the set monad cover the ops other than those, and those that ask a
function to reach no memory cover such
functions. The human ruled this on 2026-11-14, on pmatos/funk#384 (option A).
Rejected: splitting out a memory-free core dialect, whose old statements
would hold with no condition, with the memory ops beside it (option C),
which changes the dialect's structure where the versions with memory
already cover every op.

`fieldaddr`, which came after that ruling (ADR-2026-11-18-2041), and
`globaladdr` (#49) and `funcaddr` (#48) touch no memory but read an
item of the run, which the
set monad does not have, so the statements over the set monad leave them
out too: they cover the ops that
touch no memory and read no item (`Core.Op.readsItems`). The semantics with
memory carries their guarantees, by their own rules and proofs.

These hold for every core op, and for every function of a valid core
module, the ops that touch memory, `fieldaddr`, `globaladdr` and
`funcaddr` included. Monotonicity, refined arguments and congruence are
proved for the ordinary projection, in which `asm` has no computation, and
so hold for each entry from which no `asm` is reachable
(`Core.ordinary_memRuns_eq`, `lean/Koan/Core/AsmQuietRuns.lean`):

- the lawful classes with memory: `Core.lawfulDialectTotal`,
  `Core.ordinary_lawfulMonotone` and `Core.lawfulDialectMemPoison`
  (`lean/Koan/Core/MemoryRuns.lean`, `AsmOrdinaryRefine.lean`), and the class of its effects,
  `LawfulDialectEffects`, proved by `Core.lawfulDialectEffects`, from which
  its instance is built;
- progress, `Core.progress`, and no stuck path, `Core.neverStuck`;
- refined arguments, `Core.args_isRefinedBy`, which also holds for an
  invalid module;
- congruence in the callee from given memories,
  `Core.replaceBody_isRefinedBy_of_from` and
  `Core.caller_isRefinedBy_of_from`, with no condition on the callee but
  that it, the caller and their replacements reach no `asm`
  (`AssemblyFreeReplacement`; pmatos/funk#214;
  `lean/Koan/Core/MemoryCallRefine.lean`).

Each holds wherever a run names the core's memories and for every record of
the items a run gives each op (`RunItems`, `lean/Koan/Execution/RunItems.lean`),
with no hypothesis on it, and so do their `CoreGpu` counterparts. The human
ruled on 2026-11-16, on pmatos/funk#236 (Q1 A), that the run passes the module's
layouts to every op's rule and that these guarantees gain that argument.
`fieldaddr` is the first op that reads it (ADR-2026-11-18-2041): it has a
rule only with memory, as `alloca` and the loads and stores do, and meets
each obligation by its own proofs (`lean/Koan/Core/FieldAddrLaws.lean`), so
the guarantees keep their statements with no new hypothesis. `globaladdr`
reads where its global starts in the same record, in the same way
(`lean/Koan/Core/GlobalAddrLaws.lean`), and `funcaddr` where its function
starts (`lean/Koan/Core/FuncAddrLaws.lean`).
Rejected: the parser looking a layout up when it reads an op (Q1 B), which
changes every dialect's text laws.

The sum of the core and `gpu` keeps every one of them, at every work-item,
for the functions of every table of a valid module, a device module's
kernels included (`lean/Koan/Gpu/Runs.lean`, pmatos/funk#212; semantics-m1-dialects.md).

Each ordinary op that touches memory or reads the run's items establishes those
guarantees with its own memory rule and proofs. `Core.Op.memCases` joins it
to the tied ops (semantics-effects.md#soundness lists the laws files).

On 2026-12-03 the human ruled on #52 that memory refinement at a reachable
assembly instruction requires matching accesses. A fixed world receives
corresponding typed operands, readable contents and live write and escape
capabilities under one allocation renaming. Unobservable sites use
corresponding answers for the same key across the complete run
(`Core.traceAsm_matched`, `Core.traceAsm_under`). Taking the union over
possible worlds preserves this comparison under the run's own naming
(`Core.asmNoWorld_matched`); under a partial renaming #157 tracks it. The
ruling keeps unconditional argument refinement for each entry that cannot
reach assembly, in the world-free memory interpreter, where a foreign call
stops at its stand-in fault: `Core.args_isRefinedBy` proves it for an entry
from which `reachesAssembly` finds no `asm`, since such an entry runs as in
the ordinary projection (`Core.ordinary_memRuns_eq`). Once an indirect call
is in reach, `reachesAssembly` looks at every function of the table, since
the call may select any of them. The human rejected
unconditional argument refinement at an assembly site. With a poison operand the block cannot reach
a private byte containing 7. A pointer to that byte gives the otherwise
identical write-only block the option of storing 9
(`lean/KoanTest/AsmGuarantees.lean`, ADR-2026-11-09-1552).

PR pmatos/funk#382 narrowed these statements, which now cover memory-free code; beside
each is what covers the whole core:

- `Core.lawfulDialectPoison`, the lawful class in the set monad, went:
  `alloca` has no rule there. The three classes with memory replace it; in
  a dialect that lifts the set monad they hold exactly when it does
  (`LawfulDialectPoison.iff_mem`). So `Func.progress_of_lawful`,
  `Func.runs_args_isRefinedBy_of_lawful` and
  `Func.runs_replaceBody_isRefinedBy_of_lawful` no longer apply to the
  core: `Core.progress`, `Core.args_isRefinedBy` and
  `Core.replaceBody_isRefinedBy_of_from` do. The tests `coreToy_lawful`,
  `coreToyBit_lawful` and `coreProbe_lawful` went with it; their instances
  of the classes with memory stay (`lean/KoanTest/Deps.lean`,
  `lean/KoanTest/LawfulRefine.lean`).
- `Core.Op.total` and `Core.Op.total_all` ask that the op touch no memory
  and, since `fieldAddr`, read no item of the run (`Core.Op.readsItems`):
  `Core.lawfulDialectTotal` covers every op, `alloca` by
  `Core.alloca_memTotal`.
- `Core.Op.returnsOnDefined_valid` asks both too:
  `Core.lawfulDialectMemPoison` covers every valid op.
- `Core.replaceBody_isRefinedBy` and `Core.caller_isRefinedBy` ask that
  `@g` reach no memory (`Core.reachesNoMemory`), which held of every
  function before pmatos/funk#382: `Core.replaceBody_isRefinedBy_of_from` and
  `Core.caller_isRefinedBy_of_from` ask nothing of it.
- `Core.Op.liftsSetM`, `Core.Op.effects_touchesNoMemory` and
  `Core.reachesNoMemory` are about touching no memory, and the first, since
  `fieldAddr`, about reading no item too. So no version covers a memory op,
  which has no tie and declares a memory effect, or `fieldAddr`, which has
  no tie. The obligations
  they served hold through `Core.Op.memCases` and
  `Core.lawfulDialectEffects`.
- `Core.memDenoteIn_mapsDenote` still covers every op, and asks the
  morphism to keep allocation and, since stages 4e-2 and 4e-3, loads and
  stores, which `MonadMorphism.state_alloc`, `MonadMorphism.state_load` and
  `MonadMorphism.state_store` give for the state layer.

`Core.Op.liftsSetM_of_terminator` and `Core.tyAttr_bare` keep their
statements: the first has a new proof, and the second moved within
`lean/Koan/Core/Names.lean`.
