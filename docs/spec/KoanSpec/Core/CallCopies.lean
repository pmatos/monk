import VersoManual
import Koan.Core.CallCopies
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the copies of a call's aggregates, which renders `Koan.Core.CallCopies`
(ADR-2026-11-05-2012). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "The copies of a call's aggregates: readable blocks" =>

:::moduleDocs (fingerprint := "2456835630111961515")
:::

:::readable Koan.Core.unknownCopyLayout Koan.Core.copyAlloc (fingerprint := "13330293139157625462")
*Definitions: the allocation of a copy.* A copy of the layout $`l` in the
core's memory $`n` allocates the size of $`l` on the stack of $`n`, with
the layout's alignment, in the frame that is current, and gives the
pointer to its first unit with the size. When the run does not know $`l`,
which validation rules out, it is UB, and says that a `byval` or `sret`
marker names a layout the run does not know.
:::

:::readable Koan.Core.slotRule Koan.Core.byvalRule Koan.Core.sretRule (fingerprint := "13675787203654740175")
*Definitions: the three rules of a marked place.* At a result of type
`ptr<N>` marked `sret(@L)`, the call makes the result's _slot_ before it
enters the callee's frame, so in the caller's: a fresh allocation of
$`@L`'s shape. At a parameter of type `ptr<N>` marked `byval(@L)`, the
callee receives, once its frame is entered, a fresh allocation of $`@L`'s
shape in its own frame, filled by the core's `memcpy` of $`@L`'s size from
the pointer the caller passed, and the pointer to that copy; leaving the
frame frees it. At an `sret` result with a slot, before the callee's frame
is left, the call copies $`@L`'s size from the pointer the callee returns
into the slot, and its result is the pointer to the slot; with no layout
that the run knows, it is UB. Every other place does the default: no
slot, and the argument and result as they are.
:::

:::readable Koan.Core.copyRules_unmarked (fingerprint := "10159876580506586770")
*Theorem: an unmarked place does the default.* At a place with no marker
of a copy, or of a type other than a pointer, the three rules make no
slot and give the argument and the result as they are, in every way of
computing that runs the core's rules with memory.
:::
