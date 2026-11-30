import VersoManual
import Koan.Execution.MemoryFromAddrLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on turning integers into pointers in the
state layer, which renders `Koan.Execution.MemoryFromAddrLaws`
(ADR-2026-11-05-2012). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Turning integers into pointers in the state layer: readable blocks" =>

:::moduleDocs (fingerprint := "3391208224488612153")
:::

:::readable Koan.RebuildsNot (pin := Koan.Memory.Memories) (fingerprint := "9343362103510387319")
*Definition: counts no rebuild in a memory.* A computation of the state
layer over the set monad counts no rebuild in the memory $`x` when, on
each path that ends, from $`S` to $`S'`, the count of integers turned back
into pointers of $`x` is the same in $`S'` as in $`S`.
:::

:::readable Koan.rebuildsNot_lift Koan.RebuildsNot.map Koan.RebuildsNot.bind (fingerprint := "7831510769548930138")
*Theorems: building computations that count no rebuild.* A computation
with no memory counts none, and mapping the results of one that counts
none, or sequencing two that count none, counts none.
:::

:::readable Koan.fromAddr_apply Koan.fromAddr_keeps Koan.fromAddr_counts (pin := Koan.instMonadMemoryStateT) (pin := Koan.Memory.Memories.fromAddr) (fingerprint := "16991343262695752834")
*Theorems: how turning an integer into a pointer ends.* In the
{ref "The-koan-specification--Memory--The-state-layer"}[state layer] over
the set monad, the
{ref "The-koan-specification--Memory--The-memory-effect"}[memory effect]'s
turning of $`i` of the memory $`x` back into a pointer ends from the
memories $`S` in one way: with the pointer and memories that
{ref "The-koan-specification--Memory--Address-resolvers"}[turning it back]
gives. Those memories have every memory and the frames of $`S`, and count
one more call in $`x`.
:::

:::readable Koan.fromAddr_hasOutcome Koan.fromAddr_finitelyMany Koan.fromAddr_noUB (pin := Koan.HasOutcome) (pin := Koan.FinitelyMany) (pin := Koan.NoUB) (fingerprint := "15904814842870521461")
*Theorems: one outcome, never UB.* From any memories it has an outcome,
so it {ref "The-koan-specification--Memory--Totality-with-memory"}[always has an outcome],
it has one, so
{ref "The-koan-specification--Memory--Ops-of-finitely-many-outcomes"}[finitely many],
and it never ends in UB.
:::

:::readable Koan.fromAddr_writesNot Koan.fromAddr_allocatesNot Koan.fromAddr_exposesNot (pin := Koan.WritesNot) (pin := Koan.AllocatesNot) (pin := Koan.ExposesNot) (fingerprint := "10556794859539456105")
*Theorems: no memory changes.* For every memory $`y`, $`x` included, it
meets the
{ref "The-koan-specification--Memory--Memory-obligations"}[obligations]
that it writes no unit of $`y` and neither allocates nor frees in $`y`,
and it exposes nothing in $`y`.
:::

:::readable Koan.fromAddr_readsNot_ne (pin := Koan.ReadsNot) (fingerprint := "4480079762702513449")
*Theorem: it reads no other memory.* For every memory $`y \ne x`, it meets
the {ref "The-koan-specification--Memory--Memory-obligations"}[obligation]
that it does not read $`y`: replacing $`y` changes neither the pointer nor
the count. It reads its own memory: the allocation it picks depends on the
addresses and liveness there.
:::

:::readable Koan.fromAddr_refines (pin := Koan.StateRefinedBy) (fingerprint := "14625827202140861928")
*Theorem: turning an integer into a pointer is monotone.* From memories
that refine others, it gives the same pointer and memories that refine
the others'.
:::

:::readable Koan.fromAddr_rebuildsNot Koan.alloc_rebuildsNot Koan.free_rebuildsNot Koan.load_rebuildsNot Koan.store_rebuildsNot Koan.expose_rebuildsNot (fingerprint := "2489462528583720784")
*Theorems: what counts a rebuild.* Allocating, freeing, loading, storing
and exposing count no rebuild in any memory, and turning an integer back
into a pointer of $`x` counts none in any memory $`y \ne x`: only it
changes a count, and only its own memory's.
:::
