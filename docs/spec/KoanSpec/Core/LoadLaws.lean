import VersoManual
import Koan.Core.LoadLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the load obligations, which renders
`Koan.Core.LoadLaws` (ADR-2026-11-05-2012). Each block explains declarations of
that module and pins their fingerprint; the build fails when the Lean
changes under it.
-/

#doc (Manual) "Load obligations: readable blocks" =>

:::moduleDocs (fingerprint := "17806392256420005445")
:::

:::readable Koan.Core.loadAccess Koan.Core.load_denote Koan.Core.loadRule_poison Koan.Core.loadRule_value Koan.Core.load_ownRuleHas (pin := Koan.Core.loadRule) (pin := Koan.Core.memDenoteAt) (pin := Koan.OwnRuleHas) (fingerprint := "11766200464692840199")
*Definitions and theorems: $`\mathsf{load}` with memory.* In the
{ref "The-koan-specification--Memory--The-state-layer"}[state layer] over
the set monad, at the layout entries $`\ell` and naming $`\rho`, the
meaning of $`\mathsf{load}_N~o~W~a` on the operand $`p` is its
{ref "The-koan-specification--Memory--Load-rules"}[rule]: on poison, UB
from any memories and nothing else; on a pointer $`q`, the
{ref "The-koan-specification--Memory--Loads-in-the-state-layer"}[load]
through $`q` of its units from $`\rho(N)`, with its result decoded. So
what $`\mathsf{load}` runs by its own rule has a property when its rule
has it on every pointer operand.
:::

:::readable Koan.Core.load_writesNot Koan.Core.load_allocatesNot Koan.Core.load_readsNot (pin := Koan.WritesNot) (pin := Koan.ReadsNot) (pin := Koan.AllocatesNot) (fingerprint := "10519602681531605355")
*Theorems: $`\mathsf{load}` touches memory only by reading where it
declares.* At every layout $`\ell` and naming $`\rho`, and for every
memory $`y` of the run, $`\mathsf{load}_N` by its own rule writes no unit
of $`y`, and neither allocates nor frees in $`y`. It does not read any
memory $`y` that its
{ref "The-koan-specification--Execution--Effect-sets"}[effect set],
$`\mathsf{reads}(N)`, named through $`\rho`, leaves out: every
$`y \ne \rho(N)`. On a poison pointer it ends only in UB, for the same
reason from every memories; on a pointer each follows from the
{ref "The-koan-specification--Memory--Loads-in-the-state-layer"}[load's]
own laws, since decoding its units is a function of them alone.
:::

:::readable Koan.Core.load_memTotal Koan.Core.load_finitelyMany (pin := Koan.MemTotal) (pin := Koan.FinitelyMany) (fingerprint := "1565552434904552760")
*Theorems: $`\mathsf{load}` has an outcome, and at most one that ends.*
From any memories, $`\mathsf{load}` ends in UB or gives a value: it is
{ref "The-koan-specification--Memory--Totality-with-memory"}[total with memory].
It has at most one outcome that ends, a value with the memories it
started from, so it has
{ref "The-koan-specification--Memory--Ops-of-finitely-many-outcomes"}[finitely many outcomes].
:::

:::readable Koan.Core.load_memMonotone (pin := Koan.MemMonotone) (fingerprint := "3476212277959276657")
*Theorem: $`\mathsf{load}` is monotone with memory.* On a pointer operand
that refines another, from memories that refine others, $`\mathsf{load}`'s
outcomes refine the other's. A poison pointer is UB, which every outcome
refines. A defined pointer is refined only by itself, and from memories
that refine others the load faults for the same reason or loads units that
refine the others', whose decoding
{ref "The-koan-specification--Memory--Laws-of-values-in-units"}[refines]
the others' value.
:::

:::readable Koan.Core.load_memPropagates Koan.Core.load_memReturnsOnDefined (pin := Koan.MemPropagatesPoison) (pin := Koan.MemReturnsOnDefined) (fingerprint := "1237144207320472388")
*Theorems: $`\mathsf{load}` propagates poison with memory, and returns on a
defined pointer.* Its one operand is the pointer, so a poison operand gives
no result, and the UB it gives from memories $`S` is the UB that a pointer
with no provenance in its place gives from $`S`: a load through it faults.
It returns a result on a defined pointer from memories inside a call: a
fresh allocation of the units of $`\mathsf{i}W` at the load's alignment,
in memory $`\rho(N)` of $`\mathsf{Memories.empty}` entered, through the
pointer to it, gives the value its poison units decode to. So
$`\mathsf{load}` meets the
{ref "The-koan-specification--Memory--Poison-obligations-with-memory"}[poison obligations with memory].
:::
