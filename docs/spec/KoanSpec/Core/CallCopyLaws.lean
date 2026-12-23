import VersoManual
import Koan.Core.CallCopyLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the laws of the copies of a call's aggregates, which renders `Koan.Core.CallCopyLaws`
(ADR-2026-11-05-2012). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "The laws of the copies of a call's aggregates: readable blocks" =>

:::moduleDocs (fingerprint := "11106126070572597907")
:::

:::readable Koan.Core.copyLenRule_hasOutcome Koan.Core.copyLenRule_finitelyMany Koan.Core.stateRefinedBy_ub (fingerprint := "3266740319200650271")
*Theorems: a copy of a defined length.* In the state layer over the set
monad, a copy or a move of a defined length has an outcome from any
memories and finitely many outcomes that end. UB refines itself, whatever
the relation on results.
:::

:::readable Koan.Core.copyAlloc_hasOutcome Koan.Core.copyAlloc_finitelyMany Koan.Core.copyAlloc_refines (fingerprint := "6980887941854968219")
*Theorems: the allocation of a copy.* The allocation of a copy has an
outcome from any memories and finitely many outcomes, and, from memories
that refine others, it gives the same pointer and size with memories that
refine the others': memories that refine others have the same
allocations, so a fresh block is the same.
:::

:::readable Koan.Core.slotRule_hasOutcome Koan.Core.slotRule_finitelyMany Koan.Core.slotRule_refines Koan.Core.byvalRule_hasOutcome Koan.Core.byvalRule_finitelyMany Koan.Core.byvalRule_refines Koan.Core.sretRule_hasOutcome Koan.Core.sretRule_finitelyMany Koan.Core.sretRule_refines (fingerprint := "16137392629568563099")
*Theorems: the rules of a marked place.* Each of the three rules, the
slot of an `sret` result, the copy of a `byval` argument and the copy of
an `sret` result into its slot, has an outcome from any memories and
finitely many outcomes. Each is monotone: from memories that refine
others, and on an argument or a result that refines another, it gives a
value that refines the other's with memories that refine the others'. A
copy on a poison pointer is UB, which every outcome refines.
:::

:::readable Koan.Core.memHooksTotal Koan.Core.memHooksMonotone Koan.Core.memHooksFinite (fingerprint := "9433137908037605811")
*Theorems: the core's places obey the laws of calls.* Wherever a run
names the core's memories, what a call does at the places of a signature
has an outcome from any memories, is monotone with memory and has
finitely many outcomes: the laws that the theorems about calls ask of a
dialect's places.
:::
