# Scripted native worlds

A corpus test's `world` gives `koan-ref` and the test executable the same
sequence of responses. The harness builds such a module with the scripted
test builder (`examples/koan_world_build.mojo`, see
[x86-64-backend-scripted.md](x86-64-backend-scripted.md#scripted-native-test-builds)) and
`--provenance`. It generates two C files for the module and its script:

- `world_stubs.py` writes one typed stub for each declaration called
  directly or whose address the module takes, and one for each list of
  extra types passed to a variadic declaration, directly or, when the
  module takes its address, by a `call_indirect` whose types it accepts.
  The stub receives the arguments that the compiled code actually passes
  with the C ABI and hands them to the observer. A declaration's address is its stub's, and a variadic
  declaration's is a canonical trap that stops the run if C calls it: a
  `call_indirect` that reaches it calls the stub for its own extra types.
  The human ruled so on 2026-12-05 (#178); rejected: refusing a variadic
  declaration's address.
- `world_plan.py` compiles the script into a replay function: each
  response's values, memory actions and callback requests, in order.

These link with the observer (`world_observer.c` and its siblings) into the
executable. The observer records each call's arguments, the memory that the
call exposes and each callback's return in an observation file. At the
return it records the escaped allocations and their final units.
`world_observations.py` reads that file into the trace format of
`koan-ref run --world`, and `world_final.py` reads the final allocations.
The harness then judges the native trace and end against `koan-ref`'s with
the existing refinement judge (`trace_events.py`, `ends.py`), as
[world observations](testing-and-harness-corpus.md#world-observations)
says. A missing, extra or malformed observation fails the test. The
result format is ADR-2026-11-22-1336's.

## Pointer identity

On 2026-12-03 the human approved tracking pointer provenance in the
instrumented native test build, including ordinary stores, copies and
initializers (#46). The human rejected inferring provenance from a matching
address. Storing a pointer and storing its exposed address as an integer can
deposit the same bytes and grant the world different access.

Each pointer witness names its memory, its allocation or explicit absence of
provenance, and its mathematical offset. A pointer addition can wrap its
native word while its offset grows. Function arguments, results and block
parameters carry the witness alongside the program's physical value. A
pointer load recovers it from a complete, ordered series of matching
fragments. A numeric write erases the fragments for its byte range. A copy
takes its source fragments before the machine move, including when the
source and destination overlap. Global address initializers use the linked
addresses of the named items. At each boundary the observer checks the
witness against the actual addresses and bytes.

At a call or callback return, the observer grants the live allocations
named by pointer arguments or results. It then visits the contents of
escaped allocations in handle and byte order. A surviving fragment can
expose its allocation. At program return, the harness checks raw memory and
linked static identities independently and compares reachable allocations
under a single renaming.

## Planted errors, end to end

When the harness has the world builder, it also builds mutated copies of
scripted fixtures natively and judges each against `koan-ref`'s run of the
unmutated fixture (`world_mutations.py`). The mutations are a wrong stored
byte, a wrong external call, a skipped callback, a wrong callback result
and a wrong nested call. Each mutation passes only when the unmutated build
passes in the same run and the mutant fails by judgement; a build failure
or an invalid test does not count. The human approved this check, inside
the existing harness check, on 2026-12-04 (#46). Rejected: only the
judge-level planted tests, which do not show that the whole native path
catches a wrong world interaction.

## Volatile moves

A volatile access is judged by the moves that the machine made, not only by
the observer's call (#50). The human ruled on 2026-12-04 that the witness
uses x86-64 hardware watchpoints through ptrace
([ruling](https://github.com/pmatos/monk/issues/50#issuecomment-7414236080)).
Rejected: Valgrind Lackey, which its manual calls an example tool. `world_volatile.c` reports each access
to the world as an ordinary event. For a store, the event carries the bytes
that the move left in memory. When the build has volatile sites,
`volatile_native.py` runs it under `volatile_tracer.c`, a small C helper
built with `gcc`, with the run's usual limits and timeout.

- **Arming.** The tracer is the run's parent and puts an `int3` at each
  site's labels ([x86-64-backend-scripted.md](x86-64-backend-scripted.md#volatile-memory-access)).
  At `_begin`, it covers the accessed bytes from `%rcx` with 8-byte aligned
  debug-register watches: write watches for a store, read or write for a
  load. An address can differ on every run, so watches are armed per visit,
  and a visit needs at most 3 of the 4 registers.
- **Counting.** A data watch traps after its instruction, so each trap's
  `%rip` must lie after `_begin` and at most at `_end`. At `_end`, the
  tracer disarms the watches and reports the visit's moves.
- **Judging.** `volatile_witness.py` pairs each volatile act of the observed
  trace with its visit, at the same site and address. It keeps the act once
  per whole access, one move or two for an `i128`. A dropped move removes
  the act, a repeated one repeats it, and a partial `i128` is invalid. The
  usual judgement against `koan-ref` then fails.
- **Limits.** A read-or-write watch cannot tell a load's read from a write,
  and no watch sees an access's width. A run that stops early keeps its
  observed trace unwitnessed.

`check_volatile_moves.py`, which `scripts/check-harness.sh` runs, plants
each error in `volatile-observed.koan`'s assembly and requires the harness
to fail that one test.

## What a scripted native build does not judge yet

- A global initializer that names an external declaration is refused:
  validation rejects it until #182 lands. A test without a world in such a
  module builds with `monk build`, as before.

Such a test can still run on `koan-ref` alone with `expect`.
