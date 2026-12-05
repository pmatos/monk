# A run shows a trace of events and the memory that escaped, and refinement holds for every world that answers it

Status: accepted
Tier: direction; area: semantics

## Decision

- **A trace of events.** A run shows an ordered trace of events: external
  calls, volatile accesses and observable inline assembly blocks
  (ADR-2026-11-09-1552). Another dialect may add events of its own.
- **Volatile access tests.** The human ruled on 2026-12-03 that the
  harness instruments its native test build around each real volatile move.
  It supplies the same scripted load answers as `koan-ref` and compares the
  order, projected locations and values of the accesses. The ordinary build
  emits the moves without instrumentation. [Ruling on #50](https://github.com/pmatos/monk/issues/50#issuecomment-7379258253).
- **How a run ends.** A return, UB or divergence. At a return an observer sees
  the returned values and the live memory of every `export` global, of what
  escaped and of what is reachable from them or from the returned pointers.
- **Escape.** An address escapes when an op hands it to code outside the
  program, as in LLVM's capture tracking. A callback can read an `internal`
  global even while its address is private.
- **Up to renaming.** Two ends of a run match when some one-to-one renaming of
  allocations makes their observed memory equal. Raw addresses are never
  compared, not even an exposed allocation's at the end of a return. In the comparison of two runs, a pointer into a freed allocation
  is poison wherever the source has it: in observed memory, in returned
  values and in the arguments of an external call. Any value in the target
  refines it.
- **The world.** A callee that monk did not compile answers from the world:
  its results, writes into escaped memory, and heap allocations it creates or
  frees. `malloc` stays an external declaration. Before returning, the callee
  may call module functions any number of times.
  The callback runs ordinary koan inside the external call's event. Its target
  must be `export` or have an escaped address. Functions default to `internal`.
  The world may pass pointers into escaped memory or memory it allocated.
  Calling back under a `nocallback` declaration is UB. The human ruled these
  M1 rules on 2026-11-10 in #61. Under G0 (ADR-2026-10-29-2016), the
  callback uses the function's dialect and its memory model. The host calling
  convention belongs to native execution.
- The set and memory interpreters stop at a volatile load or store with a
  distinct stand-in UB. The traced interpreter checks the access and uses the
  world's answer. The human chose this over a separate nondeterministic
  world-free abstraction on 2026-12-03 in [#50](https://github.com/pmatos/monk/issues/50#issuecomment-7384822622).
- **Refinement.** A target refines a source when, for every world, each trace
  it shows is one the source shows, with poison refined as today. UB in the
  source allows only a target that first shows the source's events. The
  world answers what the target shows, so poison inside an event is refined
  by any value, as elsewhere: no world answers the source's poison and the
  target's value apart.

[semantics-m1-trace.md](../decisions/semantics-m1-trace.md) states each rule:
what each event holds, the ways an address escapes, and how tests script the
world; [semantics-m1-extcalls.md](../decisions/semantics-m1-extcalls.md)
states how an external call runs and the conditions on poison handed to
the world. The human ruled this on 2026-11-09, on pmatos/funk#207, and on 2026-11-11 on pmatos/funk#251
(what an observer sees, heap from the world) and on pmatos/funk#299 (escape, live memory
only), and on 2026-11-15 on pmatos/funk#309 (a dangling pointer in observed memory is
poison) and on pmatos/funk#233 (in returned values and call arguments too), and on
2026-11-18 on pmatos/funk#233 (poison in an event), and on 2026-11-20 on pmatos/funk#233 (no
address compared at the end of a return).

## Why

S4 makes correctness the refinement of observable behaviour (ADR-2026-10-29-2008).
`koan-ref` cannot run a function that monk did not compile, and a native run
cannot show koan's logical memory, so both sides need one model of what lies
outside the module. Escape keeps dead stores removable without hiding what
outside code can read.

## Rejected alternatives

- **An external observer for ordinary native binaries.** The instrumented
  test build can supply the scripted value at each real load and detect
  missing, duplicated or reordered accesses with equal final memory.

- **Exclude callbacks until the C frontend.** A comparator passed to
  `qsort` could then be replaced by `unreachable` under a false proof.
  M1 includes `nocallback` so declarations can express the narrower promise.
- **Calls and returned values only.** A wrong store to a global would go
  unnoticed unless a call revealed it.
- **All live memory, or every global, at the end.** Every store would become
  observable, so no dead store, not even to C's `static` data, could go.
- **Only external calls let an address escape.** Passes could delete writes
  that assembly or a volatile store had already handed out.
- **Compare freed allocations as they were before the free.** No program can
  read them without UB.
- **Every dangling pointer equals every other.** A target would still have to
  keep a dangling pointer wherever the source has one, though neither can be
  used without UB.
- **Compare a dangling pointer by its integer address,** where the memory is
  integral, and otherwise as dangling. Raw addresses would be compared, which
  the renaming exists to avoid.
- **Exact match outside observed memory.** A dangling pointer in a returned
  value or a call argument would have to match exactly, so a target would
  keep a pointer there that neither side can use without UB.
- **Related allocations keep the same address at the end of a return.** A
  pass could not move an exposed allocation, though only the integers a run
  shows carry its address.
- **A world that answers poison and a value apart.** A function that returns
  the world's answer to its argument would return different values on poison
  and on 5, so refined arguments would no longer refine its runs.
- **Heap ops in the core.** C calls allocators that monk does not know by name.
