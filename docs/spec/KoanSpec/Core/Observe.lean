import VersoManual
import Koan.Core.Observe
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the pointers of the core's values,
which renders `Koan.Core.Observe` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "The pointers of the core's values: readable blocks" =>

:::moduleDocs (fingerprint := "13927432049935591162")
:::

:::readable Koan.PoisonOr.ptrsOf Koan.PoisonOr.mapPtr Koan.Core.Ty.ptrs Koan.Core.Ty.mapPtrs (fingerprint := "3856863613502989939")
*Definition: the pointers of a core value.* A value of $`\mathtt{ptr}\langle
n\rangle` that is the pointer $`p` holds $`(n, p)`; poison and the values of
integer and float types hold none. Replacing by $`f` gives $`f_n(p)`, or
poison, for a pointer, and leaves every other value as it is.
:::

:::readable Koan.Core.instTyPointers Koan.Core.instHasPtrs (fingerprint := "9283227585914719130")
*Theorem: the core's values hold pointers.* The pointers of the core's
values, and their replacement, meet the laws of values that hold pointers:
replacing a pointer by itself changes nothing, a pointer is refined only by
itself, and poison is refined by every value.
:::
