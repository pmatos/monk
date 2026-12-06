import VersoManual
import Koan.Core.StoreFloatLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the float store obligations, which
renders `Koan.Core.StoreFloatLaws` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Float store obligations: readable blocks" =>

:::moduleDocs (fingerprint := "3793982521922394073")
:::

:::readable Koan.Core.storeFloat_denote Koan.Core.storeFloatRule_poison Koan.Core.storeFloatRule_value Koan.Core.storeFloat_ownRuleHas (pin := Koan.Core.storeFloatRule) (pin := Koan.Core.storeAccess) (pin := Koan.Core.memDenoteAt) (pin := Koan.OwnRuleHas) (fingerprint := "10064224173570280067")
*Theorems: the store of a float with memory.* In the
{ref "The-koan-specification--Memory--The-state-layer"}[state layer] over
the set monad, at the layout entries $`\ell` and naming $`\rho`, the
meaning of $`\mathsf{store}_N~o~\mathsf{float}\langle e,m \rangle~a` on
the value $`v` and the pointer $`p` is its
{ref "The-koan-specification--Memory--Float-load-and-store-rules"}[rule]: UB
on a poison pointer, from any memories, and on a pointer the store of the
encoding of $`v`'s bits as an $`\mathsf{i}W`, $`W = 1 + e + m`, with no
result. So what it runs by its own rule has a property when its rule has
it on every value and pointer.
:::

:::readable Koan.Core.storeFloat_writesNot Koan.Core.storeFloat_readsNot Koan.Core.storeFloat_allocatesNot (pin := Koan.WritesNot) (pin := Koan.ReadsNot) (pin := Koan.AllocatesNot) (fingerprint := "3412875697800153459")
*Theorems: the store of a float touches memory only by writing where it
declares.* At every layout $`\ell` and naming $`\rho`, it writes no memory
but $`\rho(N)`, the one its
{ref "The-koan-specification--Execution--Effect-sets"}[effect set],
$`\mathsf{writes}(N)`, names. It reads no memory, $`\rho(N)` included,
and neither allocates nor frees in any. Each follows from the
{ref "The-koan-specification--Memory--Stores-in-the-state-layer"}[store's]
own laws, since the units it writes are a function of its value alone.
:::

:::readable Koan.Core.storeFloat_memTotal Koan.Core.storeFloat_finitelyMany (pin := Koan.MemTotal) (pin := Koan.FinitelyMany) (fingerprint := "10880319725576384603")
*Theorems: the store of a float has an outcome, and at most one that
ends.* From any memories it ends in UB or gives the memories with its
units written: it is
{ref "The-koan-specification--Memory--Totality-with-memory"}[total with memory],
and it has
{ref "The-koan-specification--Memory--Ops-of-finitely-many-outcomes"}[finitely many outcomes].
:::

:::readable Koan.Core.storeFloat_makesNoPoison (pin := Koan.MakesNoPoison) (fingerprint := "10000654133896046467")
*Theorem: the store of a float makes no poison.* It gives no result, so no
result of it is poison, whatever it stores.
:::

:::readable Koan.Core.storeFloat_memMonotone (pin := Koan.MemMonotone) (fingerprint := "17296966791461655029")
*Theorem: the store of a float is monotone with memory.* A poison pointer
is UB, which every outcome refines. A defined pointer is refined only by
itself, and a float that refines another has an encoding that
{ref "The-koan-specification--Memory--Laws-of-values-in-units"}[refines]
the other's, unit by unit, so to memories that refine others the store
faults for the same reason or gives memories that refine the others'.
:::

:::readable Koan.Core.storeFloat_memPropagates Koan.Core.storeFloat_memReturnsOnDefined (pin := Koan.MemPropagatesPoison) (pin := Koan.MemReturnsOnDefined) (fingerprint := "1192879902137190525")
*Theorems: the store of a float propagates poison with memory, and
returns on defined operands.* It gives no result. On a poison pointer, the
UB it gives from memories $`S` is the UB that a pointer with no provenance
in its place gives, whatever the value. On a poison float and a defined
pointer it is UB only when the store of its poison units faults, and then
a store of the float whose bits are zero, as many units, faults for the
same reason. It returns on defined operands: the float whose bits are
zero, stored to a fresh allocation of its units at its alignment, in
memory $`\rho(N)` of $`\mathsf{Memories.empty}` entered. So it meets the
{ref "The-koan-specification--Memory--Poison-obligations-with-memory"}[poison obligations with memory].
:::
