# Current decisions: semantics, what an M1 run shows

This page continues semantics-m1-design.md. It says what the ADRs decide about
what a run shows in M1 and how the world outside the module answers it. It is
the record: when this page and an ADR disagree, the page wins, and the ADR is
fixed or deleted (ADR-2026-11-09-1610). ADR-2026-11-09-1540 holds the
direction decision.

These are decided designs. The spec defines traces, worlds and traced
refinement (`lean/Koan/Execution/Trace*.lean`), and what an observer sees at
a return and the world's actions on escaped memory
(`lean/Koan/Execution/Observe*.lean`, `TraceWorld.lean`), what the world sees of values and escaped memory
(`lean/Koan/Execution/TraceSeen.lean`), the core's events
(`lean/Koan/Core/Event.lean`), and scripted
worlds (`lean/Koan/Execution/TraceScript.lean`, with callbacks in
`CallbackScript.lean`), which `koan-ref run --world` takes, reporting calls and each observed end (`lean/Koan/Gpu/ScriptedSound.lean`,
[koan-ref-run-end.md](koan-ref-run-end.md)).
[semantics-m1-trace-refinement.md](semantics-m1-trace-refinement.md) says
how the refinement theorems hold over traced runs: refined arguments and
congruence in the callee, for a dialect with no event and for one that
shows events. semantics-refinement.md says what a run shows in M0.

## What a run shows

A run shows an ordered trace of events (ADR-2026-11-09-1540). The core dialect
has these kinds of event:

- An external call: the callee's symbol, its arguments, and the units of
  every escaped allocation once the call has let escape what its pointer
  arguments, and the allocations that escaped earlier, reach.
- A volatile access: load or store, the accessed location as the observer sees
  it, and the value read or written.
- An inline assembly block whose effect set says observable
  (ADR-2026-11-09-1552). semantics-m1-design.md has the rule.

The trace ends in one of three ways (ADR-2026-11-09-1540):

- a return, with the returned values and the contents of the memory an observer
  sees;
- UB;
- divergence.

Two ends of a run match when some one-to-one renaming of allocations makes
their observed memory equal. Raw addresses are never compared
(ADR-2026-11-09-1540).

Another dialect may add events of its own, such as a device's I/O, since
observations already come from the dialect (ADR-2026-11-09-1540).

The human ruled on 2026-11-20, on #51, that an external call's event holds
the units reachable from every allocation that escaped earlier, as well as
those reachable from its pointer arguments: outside code can read memory
that escaped earlier. Rejected: only the units reachable from its pointer
arguments, under which a source that stores 5 into an allocation that
escaped earlier and a target that stores 7, both calling `g()` with no
arguments and then overwriting it, could not be told apart, though `g`
could have read 5 or 7.

S4 makes correctness the refinement of observable behaviour, and the human
ruled what a run shows on 2026-11-09, on pmatos/funk#207. Rejected: calls and returned
values only, with no memory at the end of a run, so a wrong store to a global
would go unnoticed unless a call revealed it. Rejected too: all live memory at
the end of a run, which makes every store observable and forbids removing dead
stores and most memory optimizations.

## What an observer sees at a return

At a return, an observer sees the contents of (ADR-2026-11-09-1540):

- every `export` global;
- the memory reachable from them and from the returned pointers;
- the memory that escaped, and the memory reachable from it.

The human ruled this on 2026-11-11, on pmatos/funk#251. Rejected: every global is
observable, so C's `static` data could never be optimized away.

An address escapes whenever an op hands it to code outside the program, as in
LLVM's capture tracking (ADR-2026-11-09-1540):

- an external call that gets it as an argument;
- an inline assembly block whose effect set says observable;
- an inline assembly block that gets it as a pointer operand and may write
  escaped memory, when the block runs (ADR-2026-11-09-1541);
- a volatile store whose stored value is the pointer;
- `ptr.expose`.

A block without a narrower declaration may write escaped memory, so its
pointer operands escape. A pointer passed to an inline assembly block that is
not observable and may not write escaped memory does not escape, though the
block may read and write the allocation it points into and every allocation
reachable from it through stored pointers (ADR-2026-11-09-1541,
semantics-effects.md). The human ruled this escape rule on 2026-11-15, on #52.
Rejected: only observable blocks make memory escape, though such a block could
store its operand in escaped memory, where outside code could read it.

An `export` global is always observed at return. An `internal` global can
enter that observation when its address escapes or when it is reachable from
another root. Its contents can also affect the run earlier. For example, a
callback can read or write a global whose address the world has never seen
(ADR-2026-11-09-1540).

Only live allocations are compared. The contents of an allocation that the
world has freed are not (ADR-2026-11-09-1540).

A run can still hold a pointer into a freed allocation, one the world freed or
a stack allocation whose call has returned, and the renaming has nothing to map
it to. In the comparison of two runs, such a pointer is poison wherever the
source has it: in observed memory, in returned values and in the arguments of
an external call, an event of the trace. Any value in the target refines it
(ADR-2026-11-09-1540). A dangling pointer cannot be used without UB, so nothing
a program does can depend on its value.

The human ruled escape and live memory on 2026-11-11, on pmatos/funk#299. Rejected: only
external calls let an address escape, so passes could delete writes to memory
that assembly or a volatile store had already handed out. Rejected too:
compare a freed allocation as it was just before the free, though no program
can read it without UB.

The human ruled on 2026-11-15 (pmatos/funk#309), option C, that a dangling pointer in
observed memory is poison for the comparison. Rejected: every dangling pointer
equals every other, which still makes a target keep a dangling pointer wherever
the source has one. Rejected too: compare a dangling pointer by its integer
address where the memory is integral, and otherwise as dangling, which compares
raw addresses that the renaming exists to avoid. On 2026-11-15 the human ruled
on pmatos/funk#233 that a dangling pointer is poison in returned values and external-call
arguments too. Rejected: exact match outside observed memory, so a target would
keep a dangling pointer in a return or a call that neither side can use without
UB.

## How the spec states the end of a return

These are pmatos/funk#233's choices of form, within the rules above.

- **Handles.** The world never sees an allocation id. A traced run keeps
  the list of the allocations that escaped, in the order they escaped, and
  the world names each by its place in that list, its handle
  (`TraceState`). Source and target answered at the same world then get
  the same answers, by handle, though their ids differ. Rejected: answers
  that name allocation ids, compared up to a renaming of the whole trace,
  under which the world could tell source and target apart by an id.
- **Who escapes what.** The layer gives the escape effect; the op that
  hands out an address escapes each allocation it reaches, so an external
  call (#51) escapes the closure of its pointer arguments and of the
  allocations already escaped when it is made, since a pointer stored into
  escaped memory is handed out too, as in LLVM's capture tracking.
  It escapes them in an order fixed by the arguments and by where each
  pointer is stored, never by allocation ids, so that a source and a
  target that hold the same pointers in the same places give the same
  allocations the same handles: the pointer arguments
  first, in order, then, handle by handle from the first, the pointers
  that the units of each escaped live allocation hold, in the order of
  its units, each allocation that joins the list being scanned in its
  turn (`TraceState.escapeCall`). The handles it gives are exactly those
  of the allocations the call reaches, and the allocations that had
  escaped keep theirs. The human confirmed argument-first order on
  2026-11-26 on #51 (Q7). The order matters to Q6 even when the sets
  agree. A target pointer may introduce an allocation before the scan
  of previously escaped memory would reach it on the source path.
  The human rejected sorting newly escaped allocations by memory and
  allocation id. That would expose allocation order and require a total
  ordering on memory names. Walking escaped memory before the arguments
  also changes handles where a source unit holds poison.
  The checked examples cover the order of the argument roots and the
  ordered guard at the call (`KoanTest.CoreExtCallRule`,
  `KoanTest.CoreExtCallGuard`). Only a live allocation can
  escape: a dangling pointer is poison in the comparison, so it escapes
  nothing. Every allocation, the world's included, is aligned to a
  power of two (pmatos/funk#231).
  Exported globals are named roots at return, fixed in the renaming
  (#49). pmatos/funk#232 tracks `ptr.expose`.
- **The renaming.** One-to-one, partial, and closed under the live
  pointers of the allocations it relates, driven from the source's side
  (`End.SeenUnder`): it renames each allocation that the observer reaches
  (`End.SeenUnder.reachable`), and no other needs comparing. The escaped
  allocations keep their handles, so the renaming is fixed on them. An id
  that the source never allocated is renamed to one the target never
  allocated. Each fragment of a pointer holds the whole pointer, so a
  single fragment in observed memory makes its allocation reachable.
- **Where the world acts.** `TraceM.ask` applies the world's actions: a
  write inside an escaped live allocation, a heap allocation that escapes
  at once, and a free of an escaped live heap allocation. The act records
  them beside the result.
- **Addresses.** The end of a return does not compare the numeric
  addresses of the allocations it relates: an address is seen only through
  the integers a run shows, as raw addresses are never compared
  (ADR-2026-11-09-1540). The spec's end of a return and traced runs fix the
  rule `AddrRule.ignore` (`ObservedEnd`, `Func.observedRuns`); the
  comparison still takes an address rule, and every law holds for each of
  `ignore`, `same` and `exposed`. The human ruled this on 2026-11-20, on
  pmatos/funk#233. Rejected: `AddrRule.same`, under which related allocations keep the
  same address, which forbids a pass to move an exposed allocation.

- **The core's events.** `Core.Event.call` shows the symbol, projected
  arguments and escaped units after the call grants handles. Its answer
  carries results and actions. A volatile load requests a type at a projected
  location. Its act records the world's answer. A volatile store grants
  handles to pointers in the stored value, then projects the location and
  value. Accessing a location grants no handle. Pointers use world handles
  or project to poison. Events refine at the same kind by comparing observed
  values. Acts also require the same answer at each position. A load or store
  with the `volatile` qualifier runs this rule in the traced interpreter and
  consumes one typed answer in a scripted run. Observable assembly belongs to
  #52. Rejected: program allocation ids in events.
- **A sum's events.** A sum of dialects shows both sides' events, and its
  world answers each as its side does (`Koan.Sum.Trace`). So CoreGpu shows
  the core's events, since `gpu` has none. An external call goes to the
  base's external-call rule when its arguments and result types are all
  the base's, and to the other side's otherwise. This is an agent's
  choice made in #51's stage 3b. CoreGpu projects every value type
  to the core, so all of its calls to declarations use the core's rule. Rejected: dispatch by the side that owns the
  declaration, since a declaration is an item of the module and belongs
  to no side.

When the source returns no pointer and nothing escaped, the end of its
return is refined exactly when its returned values are and nothing escaped
in the target (`End.isRefinedBy_iff_vals`), so M0's tests keep their
results.

## The world

A callee that monk did not compile answers from the world. For each call, the
world gives its results and may write into memory that has escaped to it.
Behaviour is stated for a given world. The world is not the environment of
values in which a run looks names up (ADR-2026-11-09-1540).

When the world answers an external call, it may also (ADR-2026-11-09-1540):

- create fresh allocations of kind heap, in a named memory;
- free heap allocations that have escaped to it;
- return pointers into the allocations it creates, or write such pointers into
  escaped memory.

A fresh allocation has escaped to the world from the start. Once an access
reaches a heap allocation that the world freed, it is UB, as for any freed
allocation. `malloc`, `free` and their kin stay ordinary external declarations,
and no op allocates on the heap (ADR-2026-11-09-1540, ADR-2026-11-09-1548).

The human ruled this on 2026-11-11, on pmatos/funk#251. Rejected: heap ops in the core.
ADR-2026-11-09-1548 rejected them, and C code calls allocators that monk does
not know by name.

### Callbacks during an external call

The human ruled on 2026-11-10 in #61 that the world may call back zero or more
times before an external call returns. It may call any `export` function and
any function whose address has escaped to it. Functions default to `internal`.
The world chooses arguments of the function's signature. A pointer argument
must point into memory that escaped to the world or that it allocated itself.
The callback runs ordinary koan inside the external call's event. Trace
refinement and congruence in the callee must therefore cover the code that runs
there, including its effects on private module state (ADR-2026-11-09-1540).

The M1 declaration marker `nocallback` promises that the callee never calls
back into the module. Breaking that promise is UB. Waiting until the C frontend
to model callbacks would allow a proof to replace a `qsort` comparator with
`unreachable`. Restricting callbacks to escaped addresses would miss a function
C can call directly by its exported symbol.

This respects G0 (ADR-2026-10-29-2016). Callback arguments have koan types
and their pointers belong to the module's named memories. The callback runs
the chosen function with its dialect's semantics. The trace rule requires
neither host addresses nor a particular native calling convention.

Implementation belongs to #48 (linkage and escaped function pointers), #51
(the trace, refinement proofs, declaration marker and `koan-ref`) and #46
(the harness). In `koan-ref` the script chooses the callback and its arguments.
The machine suspends the external call, runs the callback, then resumes the
script when it returns. A native stub makes the same calls through real
function pointers. A fixed script can model a sequence of comparisons but
cannot choose its next comparison from the last result. Tests of libc's own
`qsort` therefore run natively.

## Refinement

A target refines a source when it does so for every world. For each world,
every trace the target shows is one the source shows, with poison refined as
today. UB in the source allows only a target that first shows the source's
events before the UB (ADR-2026-11-09-1540).

Every refinement theorem gains a quantifier over worlds. The first theorems to
be restated are those that pmatos/funk#206 and pmatos/funk#209 touch.

The world answers what the target shows: poison inside an event is refined
by any value (ADR-2026-11-09-1540). The human ruled this on 2026-11-18, on
pmatos/funk#233, option A. In the spec, the world's answer to an event is any answer, and the trace
records it. One act refines another when its event refines the other's, with
poison refined as for values, and both have the same answer, so the world
answers what the target shows: where the source shows poison in an event, the
target may show any value, and the world's answer to that value is an answer
to the source's poison, which may be any value. Refinement of traced
behaviours is then equivalent to refinement at every world, since every trace
is shown at some world. Rejected (option B): a world that answers the
source's poison and the target's value apart. Refined arguments would then fail: a function
that returns the world's answer to its argument would return different values
on poison and on 5 at a world that answers them differently.

A traced run diverges in one of two ways: it falls silent after a finite
trace, or it shows acts forever. Neither refines the other, and a run that
shows one act and then falls silent refines neither. Each op that runs by
its dialect's rule marks a step in the trace, which the world never sees (a
call marks none of its own; its callee's ops mark theirs), so divergence is
judged by when a run showed its acts: a run that may return arbitrarily late after its last act
does not fall silent after it, and a run that may show arbitrarily many acts
before it returns does not show acts forever. Rejected: judge divergence only
by the acts that a run has shown when it runs out of fuel at each budget,
which cannot tell those runs from runs that hang after the acts, or show
acts forever. A run with no event is a
traced run whose every trace is empty, and its traced refinement is its
refinement as today. M0's dialects show no event, so once they run in the
traced layer their tests keep their results.

## External calls

How an external call runs, what it lets escape and the conditions of
poison handed to the world are on
[semantics-m1-extcalls.md](semantics-m1-extcalls.md).

## Scripts and native runs

Each test supplies a scripted world: the results of each external call, in
order, and any writes into escaped memory. The script may create and free heap
allocations as part of a call's answer. It answers an observable inline
assembly block in trace order, and one without observable by the block, its
operands and the contents of the memories it declares it reads
(ADR-2026-11-09-1540, ADR-2026-11-09-1552). A test that calls an external
function must come with its script. `koan-ref run` reports the trace and the end
of the run (ADR-2026-11-09-1540). In the spec, a script is the list of the
answers, each with the world's actions, and it is the world that answers
the event after `k` acts with its answer at place `k`
(`WorldScript.world`). A finite outcome fits the script when the answers of
its trace are the script (`TOutcome.Follows`), which is being shown at that
world with as many acts as the script has answers (`TOutcome.follows_iff`).
[koan-ref-run-end.md](koan-ref-run-end.md) records the script's text and what
`koan-ref run --world` reports.

Native stubs replay scripted external calls and log their symbols, arguments,
reachable bytes and frees. A wrapper reports the live observed memory at return.

For volatile tests, the human ruled on 2026-12-03 that the native test
build instruments real accesses, supplies the same load answers as `koan-ref`,
and checks their order, locations and values. Ordinary builds emit each move
once. Native instrumentation is a later #50 stage. Its planted errors
include omitting the actual move while retaining the surrounding test
support, so the log alone cannot certify an access. Rejected: an external
observer of ordinary binaries. Both paths use the
[existing judgement](testing-and-harness.md#where-the-judgement-lives). [Ruling on #50](https://github.com/pmatos/monk/issues/50#issuecomment-7379258253).
