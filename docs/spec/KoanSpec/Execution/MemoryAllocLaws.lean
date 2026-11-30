import VersoManual
import Koan.Execution.MemoryAllocLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on allocation in the state layer, which
renders `Koan.Execution.MemoryAllocLaws` (ADR-2026-11-05-2012). Each block
explains declarations of that module and pins their fingerprint; the build
fails when the Lean changes under it.
-/

#doc (Manual) "Allocation in the state layer: readable blocks" =>

:::moduleDocs (fingerprint := "14522259558775737642")
:::

:::readable Koan.Memory.Memory.unitAt_alloc_lt Koan.Memory.Memory.unitAt_alloc_ge Koan.Memory.Memory.allocs_alloc Koan.Memory.Memory.length_of_allocs (pin := Koan.Memory.Memory.alloc) (pin := Koan.Memory.Memory.unitAt) (pin := Koan.Memory.Memory.allocs) (fingerprint := "7983291124157926802")
*Theorems: an allocation adds a block after the others.* Let $`M` be a
{ref "The-koan-specification--Memory--The-memory-model"}[memory], and
$`M'` the memory after an allocation of $`n` units, of kind $`k` and
alignment $`a`, in $`M`.

* Each unit of each allocation that $`M` has, $`M'` has unchanged.
* A unit of an allocation past those of $`M` depends only on how many
  allocations $`M` has: two memories with as many allocations give it the
  same value after the same allocation.
* The allocations of $`M'`, each with its kind, alignment, units,
  liveness and constness, are those of $`M` followed by the new one: kind
  $`k`, alignment $`a`, $`n` units, live, not constant.
* Two memories with the same allocations have as many blocks.
:::

:::readable Koan.alloc_noUB Koan.alloc_hasOutcome Koan.alloc_finitelyMany (pin := Koan.NoUB) (pin := Koan.HasOutcome) (pin := Koan.FinitelyMany) (pin := Koan.Memory.Memories.alloc) (fingerprint := "10352157704742183741")
*Theorems: an allocation has one outcome.* For every memory $`x`, kind
$`k`, size $`n` and alignment $`a`, the
{ref "The-koan-specification--Memory--The-memory-effect"}[memory effect]'s
allocation in the
{ref "The-koan-specification--Memory--The-state-layer"}[state layer]
never ends in UB, and from any memories $`S` it has exactly one outcome:
the pointer to the new allocation of $`x`, with $`S` and that allocation,
as the
{ref "The-koan-specification--Memory--The-memories-of-a-run"}[memories of a run]
allocate. So it
{ref "The-koan-specification--Memory--Totality-with-memory"}[always has an outcome],
and has
{ref "The-koan-specification--Memory--Ops-of-finitely-many-outcomes"}[finitely many].
:::

:::readable Koan.alloc_writesNot (pin := Koan.WritesNot) (fingerprint := "9038417495894381274")
*Theorem: an allocation writes no unit of any memory.* For every memory
$`y`, an allocation in $`x` meets the
{ref "The-koan-specification--Memory--Memory-obligations"}[obligation]
that it writes no unit of $`y`: the units of $`y` before it are a prefix
of the units after it. In $`x` the new allocation's units, all poison,
follow those of the allocations that were there, and every other memory
is unchanged.
:::

:::readable Koan.framesOf_alloc_ne Koan.alloc_allocatesNot (pin := Koan.AllocatesNot) (pin := Koan.Memory.Memories.framesOf) (fingerprint := "5770619766600624429")
*Theorems: an allocation in $`x` allocates in no other memory.* For every
memory $`y \ne x`, after an allocation in $`x`, the frames list the same
stack allocations of $`y`: a stack allocation records its block of $`x`
in the innermost frame, and an allocation of another kind changes no
frame. So an allocation in $`x` meets the
{ref "The-koan-specification--Memory--Memory-obligations"}[obligation]
that it allocates in no memory $`y \ne x`: $`y` keeps its allocations and
the frames its stack allocations.
:::

:::readable Koan.alloc_readsNot (pin := Koan.ReadsNot) (pin := Koan.ReadsNot.Match) (fingerprint := "18122519637841370045")
*Theorem: an allocation reads no memory.* For every memory $`y`, an
allocation meets the
{ref "The-koan-specification--Memory--Memory-obligations"}[obligation]
that it does not read $`y`. Run from memories $`S`, and from $`S` with
$`y` replaced by a memory $`m` of the same allocations, it gives:

* the same pointer, since $`m` has as many blocks as $`S`'s memory $`y`;
* memories that agree off $`y`: the same frames, and every other memory
  the same;
* in $`y`, the same allocations, and each unit either the same in both, as
  the units of a new allocation in $`y` are, or as each run had it before.
:::

:::readable Koan.alloc_refines (pin := Koan.StateRefinedBy) (fingerprint := "2383207294514587893")
*Theorem: an allocation is monotone.* From memories $`S'` that
{ref "The-koan-specification--Memory--Refining-memories"}[refine] $`S`, an
allocation in $`x` gives the same pointer as from $`S`, and memories that
refine those it gives from $`S`. So it is
{ref "The-koan-specification--Memory--Monotonicity-with-memory"}[monotone with memory],
with equal results.
:::
