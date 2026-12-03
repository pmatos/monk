# Inline assembly is an op tagged with its target, answered by the world, and an event only when its effect set says observable

Status: accepted
Tier: direction; area: semantics

## Decision

- **Shape.** An op tagged with its target, holding a template, constraints,
  operands, results, clobbers and an explicit effect set
  (ADR-2026-11-09-1541). Each module containing inline assembly declares its
  target in the file. Each block must match its enclosing module's declaration.
  A nested device module can declare a different target from its host.
- **The effect set decides.** With observable, running the block is an event
  of the trace (ADR-2026-11-09-1540), as GCC's `asm volatile` is. Without it,
  the block adds no event, as GCC's plain `asm`, and passes may delete, merge
  or move it within its declared reads and writes.
- **The answer.** The world answers a block with its results and the writes
  its effects allow: an observable block in trace order, and one without
  observable by the block, its operands and the contents of the memories it
  declares it reads. `koan-ref` takes the answer from the test's script.
- **Without a world.** The set and memory interpreters represent the possible
  answers for both forms. Each answer obeys the declared effects. Repeated
  executions of an unobservable block with the same operands and read contents
  receive the same answer within a run. The human ruled this on 2026-12-03 on #52.
- **Refinement.** Across a reachable block, memory refinement requires
  matching accesses: operands, read contents, live allocations and
  capabilities under the run's renaming, with one keyed answer per key for
  the run. Code that cannot reach assembly keeps unconditional refinement.
  The human ruled this on 2026-12-03 on #52.
- **In M1:** the spec, the parser, printer and verifier on both sides, and
  `koan-ref`. Until M4 the naive backend rejects inline assembly with a
  diagnostic.

[semantics-m1-design.md](../decisions/semantics-m1-design.md) states each
rule. The human ruled this on 2026-11-09, on pmatos/funk#220, and on 2026-11-11 on pmatos/funk#251
(the effect set decides) and on pmatos/funk#299 (the answer depends on the memory read).
The human ruled on 2026-12-03 in [#52](https://github.com/pmatos/monk/issues/52#issuecomment-7379257036)
that the enclosing module declares the target.

## Why

The Linux kernel (M5) and the system headers of C and C++ (M4) need inline
assembly, and the spec cannot know what a block does. G0 forbids anything that
makes koan CPU-only, so the block names its target and the world answers it.
Keying an unobservable block on the memory it reads stops a pass from hoisting
a block that reads changing memory out of a loop.

## Rejected alternatives

- **Unconditional refinement across a block.** A block given poison where
  the source gave a pointer could write a byte the source cannot reach.
- **Let the caller supply the target.** The same file could pass one validator
  and fail the other depending on which target each caller selected.
- **Stand-in UB without a world.** An assembly block can have defined answers
  in this interpretation, including distinct results for the same observable
  block at different occurrences.
- **The backend emits it in M1.** GCC constraint handling would join the IR
  milestone.
- **A reserved hook only, shaped in M4.** The format would not be settled when
  M1 claims the IR is complete.
- **Every block is an event.** Observable would mean nothing for a block, and
  passes could never remove one that only computes.
- **Key an unobservable block by the block and its operands only.** A block
  that reads changing memory would have to be marked observable, which is
  surprising and makes a common kind of block run worse.
