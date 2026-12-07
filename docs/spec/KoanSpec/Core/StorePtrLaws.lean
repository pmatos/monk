import VersoManual
import Koan.Core.StorePtrLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the pointer store obligations, which
renders `Koan.Core.StorePtrLaws` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Pointer store obligations: readable blocks" =>

:::moduleDocs (fingerprint := "9282238487260749629")
:::

:::readable Koan.Core.storePtrAccess Koan.Core.storePtr_denote Koan.Core.storePtr_ownRuleHas (pin := Koan.Core.storePtrRule) (pin := Koan.Core.memDenoteAt) (pin := Koan.OwnRuleHas) (fingerprint := "17797270971359992361")
*Definitions and theorems: the store of a pointer with memory.* In the
{ref "The-koan-specification--Memory--The-state-layer"}[state layer] over
the set monad, at the layout entries $`\ell` and naming $`\rho`, the
meaning of $`\mathsf{store}_N~o~\mathsf{ptr}\langle M \rangle~a` on the
value $`v` and the pointer $`p` is its
{ref "The-koan-specification--Memory--Pointer-load-and-store-rules"}[rule].
So what it runs by its own rule has a property when its rule has it on
every value and pointer.
:::

:::readable Koan.Core.storePtr_writesNot Koan.Core.storePtr_readsNot Koan.Core.storePtr_allocatesNot (pin := Koan.WritesNot) (pin := Koan.ReadsNot) (pin := Koan.AllocatesNot) (fingerprint := "12095511661885182568")
*Theorems: the store of a pointer touches memory only by writing where it
declares.* At every layout $`\ell` and naming $`\rho`, it writes no memory
but $`\rho(N)`, the one its
{ref "The-koan-specification--Execution--Effect-sets"}[effect set],
$`\mathsf{writes}(N)`, names. It reads no memory, $`\rho(N)` included,
and neither allocates nor frees in any. Each follows from the
{ref "The-koan-specification--Memory--Stores-in-the-state-layer"}[store's]
own laws, since the units it writes are a function of its value alone.
:::

:::readable Koan.Core.storePtr_memTotal Koan.Core.storePtr_finitelyMany (pin := Koan.MemTotal) (pin := Koan.FinitelyMany) (fingerprint := "17852066384900792298")
*Theorems: the store of a pointer has an outcome, and at most one that
ends.* From any memories it ends in UB or gives the memories with its
units written: it is
{ref "The-koan-specification--Memory--Totality-with-memory"}[total with memory],
and it has
{ref "The-koan-specification--Memory--Ops-of-finitely-many-outcomes"}[finitely many outcomes].
:::

:::readable Koan.Core.storePtr_makesNoPoison (pin := Koan.MakesNoPoison) (fingerprint := "9453358556582058012")
*Theorem: the store of a pointer makes no poison.* It gives no result, so
no result of it is poison, whatever it stores.
:::

:::readable Koan.Core.storePtr_memMonotone (pin := Koan.MemMonotone) (fingerprint := "15877397029450994639")
*Theorem: the store of a pointer is monotone with memory.* A poison
pointer is UB, which every outcome refines. A defined pointer is refined
only by itself, and a value that refines another has an encoding that
{ref "The-koan-specification--Memory--Laws-of-values-in-units"}[refines]
the other's, unit by unit, so to memories that refine others the store
faults for the same reason or gives memories that refine the others'.
:::

:::readable Koan.Core.storePtr_memPropagates Koan.Core.storePtr_memReturnsOnDefined (pin := Koan.MemPropagatesPoison) (pin := Koan.MemReturnsOnDefined) (fingerprint := "3527859125172230730")
*Theorems: the store of a pointer propagates poison with memory, and
returns on defined operands.* It gives no result. On a poison pointer, the
UB it gives from memories $`S` is the UB that a pointer with no
provenance in its place gives, whatever the value. On a poison value and
a defined pointer it is UB only when the store of its poison units
faults, and then a store of a pointer with no provenance in its place, as
many units, faults for the same reason. It returns on defined operands:
a pointer with no provenance, stored to a fresh allocation of its units
at its alignment, in memory $`\rho(N)` of $`\mathsf{Memories.empty}`
entered. So it meets the
{ref "The-koan-specification--Memory--Poison-obligations-with-memory"}[poison obligations with memory].
:::
