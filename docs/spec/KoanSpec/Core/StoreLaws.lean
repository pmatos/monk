import VersoManual
import Koan.Core.StoreLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the store obligations, which renders
`Koan.Core.StoreLaws` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Store obligations: readable blocks" =>

:::moduleDocs (fingerprint := "3757730004236570729")
:::

:::readable Koan.Memory.Memory.storeAligned_error_length Koan.Memory.Memories.store_error_length (pin := Koan.Memory.Memory.storeAligned) (pin := Koan.Memory.Memories.store) (fingerprint := "8707568094531949242")
*Theorems: a store faults by how many units it writes.* If an aligned store
of the units $`u^*` through $`p`, aligned to $`a`, faults for the reason
$`f`, in one memory or in a memory of a run, then a store of any units
$`u'^*` with as many units as $`u^*` through $`p`, aligned to $`a`, faults
for $`f` too. A store locates its units by their number alone, and its
alignment check reads the allocations, not the units.
:::

:::readable Koan.Core.storeAccess Koan.Core.store_denote Koan.Core.storeRule_poison Koan.Core.storeRule_value Koan.Core.store_ownRuleHas (pin := Koan.Core.storeRule) (pin := Koan.Core.memDenoteAt) (pin := Koan.OwnRuleHas) (fingerprint := "16250066776098042675")
*Definitions and theorems: $`\mathsf{store}` with memory.* In the
{ref "The-koan-specification--Memory--The-state-layer"}[state layer] over
the set monad, at the layout entries $`\ell` and naming $`\rho`, the
meaning of $`\mathsf{store}_N~o~W~a` on the operands $`v` and $`p` is its
{ref "The-koan-specification--Memory--Store-rules"}[rule]: on a poison
pointer, UB from any memories and nothing else; on a pointer $`q`, the
{ref "The-koan-specification--Memory--Stores-in-the-state-layer"}[store]
through $`q` of the units of $`v` to $`\rho(N)`, with no result. So what
$`\mathsf{store}` runs by its own rule has a property when its rule has it
on every value and pointer operand.
:::

:::readable Koan.Core.store_writesNot Koan.Core.store_readsNot Koan.Core.store_allocatesNot (pin := Koan.WritesNot) (pin := Koan.ReadsNot) (pin := Koan.AllocatesNot) (fingerprint := "8506071596961850426")
*Theorems: $`\mathsf{store}` touches memory only by writing where it
declares.* At every layout $`\ell` and naming $`\rho`, and for every
memory $`y` of the run, $`\mathsf{store}_N` by its own rule writes no unit
of any memory $`y` that its
{ref "The-koan-specification--Execution--Effect-sets"}[effect set],
$`\mathsf{writes}(N)`, named through $`\rho`, leaves out: every
$`y \ne \rho(N)`. It reads no memory, $`\rho(N)` included, and neither
allocates nor frees in any. On a poison pointer it ends only in UB, for
the same reason from every memories; on a pointer each follows from the
{ref "The-koan-specification--Memory--Stores-in-the-state-layer"}[store's]
own laws, since the units it writes are a function of its value alone.
:::

:::readable Koan.Core.store_memTotal Koan.Core.store_finitelyMany (pin := Koan.MemTotal) (pin := Koan.FinitelyMany) (fingerprint := "17484417238087291011")
*Theorems: $`\mathsf{store}` has an outcome, and at most one that ends.*
From any memories, $`\mathsf{store}` ends in UB or gives the memories with
its units written: it is
{ref "The-koan-specification--Memory--Totality-with-memory"}[total with memory].
It has at most one outcome that ends, so it has
{ref "The-koan-specification--Memory--Ops-of-finitely-many-outcomes"}[finitely many outcomes].
:::

:::readable Koan.Core.store_makesNoPoison (pin := Koan.MakesNoPoison) (fingerprint := "8672511651121917236")
*Theorem: $`\mathsf{store}` makes no poison.* It gives no result, so no
result of it is poison, whatever it stores.
:::

:::readable Koan.Core.store_memMonotone (pin := Koan.MemMonotone) (fingerprint := "12742560136888113180")
*Theorem: $`\mathsf{store}` is monotone with memory.* On operands that
refine others, to memories that refine others, $`\mathsf{store}`'s
outcomes refine the other's. A poison pointer is UB, which every outcome
refines. A defined pointer is refined only by itself, and a value that
refines another has an encoding that
{ref "The-koan-specification--Memory--Laws-of-values-in-units"}[refines]
the other's, unit by unit, so the store faults for the same reason or
gives memories that refine the others'.
:::

:::readable Koan.Core.store_memPropagates Koan.Core.store_memReturnsOnDefined (pin := Koan.MemPropagatesPoison) (pin := Koan.MemReturnsOnDefined) (fingerprint := "6665871209774258513")
*Theorems: $`\mathsf{store}` propagates poison with memory, and returns on
defined operands.* It gives no result, so a poison operand gives no poison
result. On a poison pointer, the UB it gives from memories $`S` is the UB
that a pointer with no provenance in its place gives from $`S`, whatever
the value. On a poison value and a defined pointer it is UB only when the
store of its poison units faults, and then a store of the zero of
$`\mathsf{i}W` in its place, as many units, faults for the same reason. It
returns on defined operands from memories inside a call: the zero of
$`\mathsf{i}W`, stored to a fresh allocation of its units at the store's
alignment, in memory $`\rho(N)` of $`\mathsf{Memories.empty}` entered.
So $`\mathsf{store}` meets the
{ref "The-koan-specification--Memory--Poison-obligations-with-memory"}[poison obligations with memory].
:::
