import VersoManual
import Koan.Core.CallMarkers
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the markers of a call's aggregates, which renders `Koan.Core.CallMarkers`
(ADR-2026-11-05-2012). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "The markers of a call's aggregates: readable blocks" =>

:::moduleDocs (fingerprint := "3340680342320001149")
:::

:::readable Koan.Core.layoutArg? Koan.Core.markedLayout? Koan.Core.byvalLayout? Koan.Core.sretLayout? Koan.Core.copyMarked (fingerprint := "10005551505576718090")
*Definitions: the layout a marker names.* The attributes of a place of a
signature name a layout $`L` through a marker $`w` when they are exactly
$`[w(@L)]`: one marker, whose arguments are exactly the symbol $`@L`. A parameter's `byval(@L)` and a result's `sret(@L)` name their
layouts this way; any other list of attributes, the core's extension
markers such as `sext` included, names none. A place holds a _marker of a
copy_ when it names a layout by `byval` or by `sret`.
:::

:::readable Koan.Core.siteMarks Koan.Core.siteMarks_nil (fingerprint := "680123210680394432")
*Definition: the marks of a call's arguments.* A direct call's markers
`byval(i, @L)` (#53, stage 7b) give its operand $`i` the attributes
$`[\mathsf{byval}(@L)]`, the marker of a parameter, and an operand that no
marker names none. These are the core's `siteAttrs` of a call, through
which an extra operand passes by value as a `byval` parameter does. A call
with no markers marks none of its arguments.
:::

:::readable Koan.Core.placeEffects (fingerprint := "14938481020653184035")
*Definition: the effects of a place.* A place of type `ptr<N>` that holds
a marker of a copy may read, write and allocate in memory $`N`, and may
end in UB: through a poison pointer, or a layout the run does not know.
Any other place, of another type or with no marker, declares no effect,
since what a call does there is the default. No place declares poison: a
copy gives a pointer to fresh or given memory.
:::
