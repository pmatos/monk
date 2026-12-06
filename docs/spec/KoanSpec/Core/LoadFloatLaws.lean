import VersoManual
import Koan.Core.LoadFloatLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the float load obligations, which
renders `Koan.Core.LoadFloatLaws` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Float load obligations: readable blocks" =>

:::moduleDocs (fingerprint := "2739794381142455635")
:::

:::readable Koan.Core.loadFloat_denote Koan.Core.loadFloatRule_poison Koan.Core.loadFloatRule_value Koan.Core.loadFloat_ownRuleHas (pin := Koan.Core.loadFloatRule) (pin := Koan.Core.loadAccess) (pin := Koan.Core.memDenoteAt) (pin := Koan.OwnRuleHas) (fingerprint := "12684722751454386531")
*Theorems: the load of a float with memory.* In the
{ref "The-koan-specification--Memory--The-state-layer"}[state layer] over
the set monad, at the layout entries $`\ell` and naming $`\rho`, the
meaning of $`\mathsf{load}_N~o~\mathsf{float}\langle e,m \rangle~a` on the
pointer $`p` is its
{ref "The-koan-specification--Memory--Float-load-and-store-rules"}[rule]: UB
on a poison pointer, from any memories, and on a pointer the load of the
units of $`\mathsf{i}W`, $`W = 1 + e + m`, decoded. So what it runs by its
own rule has a property when its rule has it on every pointer.
:::

:::readable Koan.Core.loadFloat_writesNot Koan.Core.loadFloat_allocatesNot Koan.Core.loadFloat_readsNot (pin := Koan.WritesNot) (pin := Koan.ReadsNot) (pin := Koan.AllocatesNot) (fingerprint := "8487351662213688824")
*Theorems: the load of a float touches memory only by reading where it
declares.* At every layout $`\ell` and naming $`\rho`, it writes no unit
of any memory, allocates and frees in none, and reads no memory but
$`\rho(N)`, the one its
{ref "The-koan-specification--Execution--Effect-sets"}[effect set],
$`\mathsf{reads}(N)`, names. Each follows from the
{ref "The-koan-specification--Memory--Loads-in-the-state-layer"}[load's]
own laws.
:::

:::readable Koan.Core.loadFloat_memTotal Koan.Core.loadFloat_finitelyMany (pin := Koan.MemTotal) (pin := Koan.FinitelyMany) (fingerprint := "10030532844067722667")
*Theorems: the load of a float has an outcome, and at most one that
ends.* From any memories it ends in UB or gives a value, a float or
poison: it is
{ref "The-koan-specification--Memory--Totality-with-memory"}[total with memory],
and it has
{ref "The-koan-specification--Memory--Ops-of-finitely-many-outcomes"}[finitely many outcomes].
:::

:::readable Koan.Core.loadFloat_memMonotone (pin := Koan.MemMonotone) (fingerprint := "18336425752755174847")
*Theorem: the load of a float is monotone with memory.* A poison pointer
is UB, which every outcome refines. On the same pointer, from memories
that refine others, the load faults for the same reason or loads units
that refine the others', and their decoding as the integer of the float's
bits {ref "The-koan-specification--Memory--Laws-of-values-in-units"}[refines]
the others' value.
:::

:::readable Koan.Core.loadFloat_memPropagates Koan.Core.loadFloat_memReturnsOnDefined (pin := Koan.MemPropagatesPoison) (pin := Koan.MemReturnsOnDefined) (fingerprint := "12272245807943537248")
*Theorems: the load of a float propagates poison with memory, and returns
on defined operands.* A poison pointer gives no result, and the UB it
gives from memories $`S` is the UB of a pointer with no provenance in its
place, from $`S`. From memories inside a call that hold a fresh allocation
of its units at its alignment, the load through the pointer to it gives
the value its poison units decode to. So it meets the
{ref "The-koan-specification--Memory--Poison-obligations-with-memory"}[poison obligations with memory].
:::
