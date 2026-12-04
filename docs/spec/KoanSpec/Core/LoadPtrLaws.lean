import VersoManual
import Koan.Core.LoadPtrLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the pointer load obligations, which
renders `Koan.Core.LoadPtrLaws` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Pointer load obligations: readable blocks" =>

:::moduleDocs (fingerprint := "13450516489666521033")
:::

:::readable Koan.Core.loadPtrAccess Koan.Core.loadPtr_denote Koan.Core.loadPtr_ownRuleHas (pin := Koan.Core.loadPtrRule) (pin := Koan.Core.memDenoteAt) (pin := Koan.OwnRuleHas) (fingerprint := "17265397327920521785")
*Definitions and theorems: the load of a pointer with memory.* In the
{ref "The-koan-specification--Memory--The-state-layer"}[state layer] over
the set monad, at the layout entries $`\ell` and naming $`\rho`, the
meaning of $`\mathsf{load}_N~o~\mathsf{ptr}\langle M \rangle~a` on the
pointer $`p` is its
{ref "The-koan-specification--Memory--Pointer-load-and-store-rules"}[rule].
So what it runs by its own rule has a property when its rule has it on
every pointer.
:::

:::readable Koan.Core.loadPtr_writesNot Koan.Core.loadPtr_allocatesNot Koan.Core.loadPtr_readsNot (pin := Koan.WritesNot) (pin := Koan.ReadsNot) (pin := Koan.AllocatesNot) (fingerprint := "14396125380382382649")
*Theorems: the load of a pointer touches memory only by reading where it
declares.* At every layout $`\ell` and naming $`\rho`, it writes no unit
of any memory, allocates and frees in none, and reads no memory but
$`\rho(N)`, the one its
{ref "The-koan-specification--Execution--Effect-sets"}[effect set],
$`\mathsf{reads}(N)`, names: never the memory $`M` of the pointer it
loads. Each follows from the
{ref "The-koan-specification--Memory--Loads-in-the-state-layer"}[load's]
own laws.
:::

:::readable Koan.Core.loadPtr_memTotal Koan.Core.loadPtr_finitelyMany (pin := Koan.MemTotal) (pin := Koan.FinitelyMany) (fingerprint := "4154520801570131254")
*Theorems: the load of a pointer has an outcome, and at most one that
ends.* From any memories it ends in UB or gives a value, a pointer or
poison: it is
{ref "The-koan-specification--Memory--Totality-with-memory"}[total with memory],
and it has
{ref "The-koan-specification--Memory--Ops-of-finitely-many-outcomes"}[finitely many outcomes].
:::

:::readable Koan.Core.loadPtr_memMonotone (pin := Koan.MemMonotone) (fingerprint := "16419038665475918831")
*Theorem: the load of a pointer is monotone with memory.* A poison
pointer is UB, which every outcome refines. On the same pointer, from
memories that refine others, the load faults for the same reason or loads
units that refine the others', and their decoding as a pointer
{ref "The-koan-specification--Memory--Laws-of-values-in-units"}[refines]
the others' value.
:::

:::readable Koan.Core.loadPtr_memPropagates Koan.Core.loadPtr_memReturnsOnDefined (pin := Koan.MemPropagatesPoison) (pin := Koan.MemReturnsOnDefined) (fingerprint := "3370745143613774292")
*Theorems: the load of a pointer propagates poison with memory, and
returns on defined operands.* A poison pointer gives no result, and the
UB it gives from memories $`S` is the UB of a pointer with no provenance
in its place, from $`S`. From memories inside a call that hold a fresh
allocation of its units at its alignment, the load through the pointer to
it gives the value its poison units decode to. So it meets the
{ref "The-koan-specification--Memory--Poison-obligations-with-memory"}[poison obligations with memory].
:::
