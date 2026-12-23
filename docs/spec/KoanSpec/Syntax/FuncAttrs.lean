import VersoManual
import Koan.Syntax.FuncAttrs
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on a signature's attributes, which
renders `Koan.Syntax.FuncAttrs` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "A signature's attributes: readable blocks" =>

:::moduleDocs (fingerprint := "5470034348778424149")
:::

:::readable Koan.padAttrs Koan.trimAttrs Koan.AttrsTrimmed Koan.Func.paramAttrsAll Koan.Func.resultAttrsAll (fingerprint := "17795808718378501734")
*Definitions: the attributes of each place.* A function holds lists of
attributes for its parameters, or its results, its places, in a short
form: one list for each of the first places, and none for the rest, with
no empty list at the end.

* $`\mathrm{pad}_n(A)` gives the attributes of each of $`n` places: the
  $`i`th list of $`A`, or the empty list when $`A` has none at $`i`.
* $`\mathrm{trim}(A)` leaves out the empty lists at the end of $`A`.
* $`A` has the form a function holds for $`n` places when it has at most
  $`n` lists and its last list, if any, is not empty. Whether it does can
  be decided.
* The attributes of each parameter of a function $`f` are
  $`\mathrm{pad}_{|\mathsf{params}|}(\mathsf{paramAttrs})`, and those of
  each result $`\mathrm{pad}_{|\mathsf{results}|}(\mathsf{resultAttrs})`.

The text writes the attributes of every place, and decoding gives back
the short form, so a function has one tree, and one text. The attributes
come after a type, as in the core's extension markers in
`func @f(%c: i8 sext) -> i8 zext`. The dialect of each type says which it
allows, and a function whose parameters end in `...` is not valid: only an
external declaration may be variadic.
:::

:::readable Koan.markersAgree (fingerprint := "593137796163784228")
*Definition: agreement of extension markers.* A signature place may ask
for an extension, $`\mathsf{some}\ \mathsf{true}` to extend by sign or
$`\mathsf{some}\ \mathsf{false}` with zeros, as the dialect's
$`\mathrm{extMarker?}` reads it from its attributes; the core's `sext` and
`zext` do. $`\mathrm{markersAgree}(a^*, b^*)` holds when every place that
$`a^*` marks is marked the same way at the same place of $`b^*`; $`b^*`
may mark a place that $`a^*` does not. A tail call's callee, direct or
picked, marks its results as its caller does in this sense
(ADR-2026-11-09-1553).
:::

:::readable Koan.Extern.func (fingerprint := "11601690487296667978")
*Definition: the function whose header a declaration writes.* An
{ref "The-koan-specification--Abstract-syntax--Modules___-functions___-blocks-and-ops"}[external declaration]
$`e` writes the header of a function: $`\mathrm{func}(e)` has the symbol,
the parameters, the results, the attributes and the `...` of $`e`, and a
body of the core's kind with no blocks. This header has internal linkage,
so no linkage word is written on an external declaration. The text of $`e`, its tree and its
round trip are those of $`\mathrm{func}(e)`, with the kind `extern` in
place of `func`, and the attributes of each of its places are those of
$`\mathrm{func}(e)`.
:::

:::readable Koan.Func.marked Koan.Extern.marked (fingerprint := "6947405259361064624")
*Definition: a marked signature.* A function's or an external declaration's
signature is _marked_ when a place of it, a parameter or a result, carries
an attribute. A signature that carries none runs as it did before the call
hooks of #53; a declaration whose signature is marked has the frame of a
marked external call at the world (`Koan.Func.extCallAwait`).
:::

:::readable Koan.Extern.atSite Koan.Extern.atSite_name Koan.Extern.atSite_nil (fingerprint := "17286099493808523121")
*Definition: the declaration at a call.* A call on operands of the types
$`t_1, \dots, t_n` may mark each of its arguments with attributes $`a_i^*`
(#53, stage 7b): an extra operand of a call to a variadic declaration has
no parameter to carry a marker, so the call carries it. The declaration
$`e` at such a call has, after its own parameters, a parameter of type
$`t_i` with the call's attributes $`a_i^*` for each extra operand $`i`, and
accepts no more. When the call marks no extra operand it is $`e` itself,
so a call that marks nothing runs as before. The declaration at a call has
$`e`'s symbol.
:::
