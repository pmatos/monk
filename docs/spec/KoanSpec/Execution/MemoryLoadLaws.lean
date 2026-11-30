import VersoManual
import Koan.Execution.MemoryLoadLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on loads in the state layer, which
renders `Koan.Execution.MemoryLoadLaws` (ADR-2026-11-05-2012). Each block
explains declarations of that module and pins their fingerprint; the build
fails when the Lean changes under it.
-/

#doc (Manual) "Loads in the state layer: readable blocks" =>

:::moduleDocs (fingerprint := "13691520693180295742")
:::

:::readable Koan.load_apply Koan.load_keeps (pin := Koan.instMonadMemoryStateT) (pin := Koan.Memory.Memories.load) (fingerprint := "9020989855485689575")
*Theorems: how a load ends.* In the
{ref "The-koan-specification--Memory--The-state-layer"}[state layer] over
the set monad, the
{ref "The-koan-specification--Memory--The-memory-effect"}[memory effect]'s
load of $`n` units of the memory $`x` through $`p`, aligned to $`\alpha`
units, ends from the memories $`S` in one of two ways: with the units
$`\vec{x}` that the aligned load of $`S`'s memory $`x` gives, and the
memories $`S` unchanged; or in UB, for the reason of the fault that the
aligned load gives. A load that ends keeps the memories.
:::

:::readable Koan.load_hasOutcome Koan.load_finitelyMany (pin := Koan.HasOutcome) (pin := Koan.FinitelyMany) (fingerprint := "5703409642665108967")
*Theorems: a load has one outcome.* From any memories a load has an
outcome, so it
{ref "The-koan-specification--Memory--Totality-with-memory"}[always has an outcome],
and at most one that ends, so it has
{ref "The-koan-specification--Memory--Ops-of-finitely-many-outcomes"}[finitely many].
:::

:::readable Koan.load_writesNot Koan.load_allocatesNot (pin := Koan.WritesNot) (pin := Koan.AllocatesNot) (fingerprint := "16045749947846452575")
*Theorems: a load changes no memory.* For every memory $`y`, a load meets
the {ref "The-koan-specification--Memory--Memory-obligations"}[obligations]
that it writes no unit of $`y`, and neither allocates nor frees in $`y`:
a path that ends keeps the memories.
:::

:::readable Koan.load_readsNot (pin := Koan.ReadsNot) (pin := Koan.ReadsNot.Match) (fingerprint := "17150738745711551300")
*Theorem: a load reads only its own memory.* For every memory $`y \ne x`,
a load of $`x` meets the
{ref "The-koan-specification--Memory--Memory-obligations"}[obligation]
that it does not read $`y`. Run from memories $`S`, and from $`S` with
$`y` replaced by a memory $`m` of the same allocations, it faults for the
same reason in both, or loads the same units in both, since the memory
$`x` is the same; each run ends with the memories it started from, which
agree off $`y`, and whose units of $`y` are those each run had.
:::

:::readable Koan.load_refines (pin := Koan.StateRefinedBy) (pin := Koan.Memory.Memories.IsRefinedBy) (fingerprint := "9991006417053492822")
*Theorem: a load is monotone.* From memories $`S'` that
{ref "The-koan-specification--Memory--Refining-memories"}[refine] $`S`, a
load faults for the same reason as from $`S`, or loads units that refine
those it loads from $`S`, with $`S'` and $`S` unchanged. So it is
{ref "The-koan-specification--Memory--Monotonicity-with-memory"}[monotone with memory],
its units refined unit by unit.
:::
