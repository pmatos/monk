import VersoManual
import Koan.Core.CallCopyMaps
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the copies of a call's aggregates under a morphism, which renders `Koan.Core.CallCopyMaps`
(ADR-2026-11-05-2012). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "The copies of a call's aggregates under a morphism: readable blocks" =>

:::moduleDocs (fingerprint := "3693479590414170370")
:::

:::readable Koan.Core.copyLenRule_map Koan.Core.copyAlloc_map Koan.Core.slotRule_map Koan.Core.byvalRule_map Koan.Core.sretRule_map (fingerprint := "2003917632059076990")
*Theorems: a morphism maps the copies.* A monad morphism between two
monads with memory that keeps choice and UB maps a copy or a move of a
defined length in the one to the same in the other when it keeps loads and
stores; the allocation of a copy when it keeps allocation; the making of a
result's slot when it keeps allocation; and the copy of a `byval` argument
and of an `sret` result when it keeps allocation, loads and stores. So the
core's semantics with memory over the tree of choices maps to the one over
the set monad, its copies included.
:::
