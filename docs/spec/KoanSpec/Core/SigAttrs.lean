import VersoManual
import Koan.Core.SigAttrs
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the core's signature markers, which renders `Koan.Core.SigAttrs`
(ADR-2026-11-05-2012). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "The core's signature markers: readable blocks" =>

:::moduleDocs (fingerprint := "18330145176784368157")
:::

:::readable Koan.Core.layoutOver Koan.Core.Ty.sigAttrsAllowed (fingerprint := "6267211525361495294")
*Definition: the attributes a core type allows in a signature.* A
parameter or a result of a core type $`t` may carry the attributes $`a^*`
after its type when $`a^*` is empty, or in three cases. When $`t` is
$`\mathsf{i}N` with $`N < 32`, $`a^*` may be one word, `sext` or `zext`
(ADR-2026-11-09-1547): an extension marker, by which a marked parameter is
extended by the caller and a marked result by the callee, by its sign with
`sext` and with zeros with `zext`, so that the other side may rely on it.
When $`t` is $`\mathsf{ptr}\langle N\rangle`, a parameter may carry
`byval(@L)` and a result `sret(@L)`, when the function has no other result
and $`@L` names a layout of the function's table over the memory $`N`
(#53, ADR-2026-11-09-1550; the human's ruling Q3 A of 2026-12-05). No other
type, and no other place, carries an attribute. This is the core's rule
$`\vdash t~a^*~\text{valid}`.
:::

:::readable Koan.Core.pairTable (fingerprint := "11599043645686827246")
*Example: a table of one layout.* The table that names one layout,
`@pair`, over memory 0, with two fields. With it, `byval(@pair)` passes a
`ptr` parameter by value and `sret(@pair)` the one result of type `ptr`,
while each marker on the other kind of place, on a pointer of memory 1,
beside a second result or naming a layout the table lacks is rejected.
:::

:::readable Koan.Core.ascending Koan.Core.sitesAllowed (fingerprint := "10513642445403151912")
*Definition: the markers a call may carry.* A call on operands of the
types $`t_0, \dots, t_{n-1}` to a declaration with $`p` parameters may
carry the markers `byval(i, @L)` (#53, stage 7b) when each marks an extra
operand, $`p \le i < n`, whose type may carry the parameter's marker
`byval(@L)`: $`t_i` is $`\mathsf{ptr}\langle N\rangle` and $`@L` a layout of the
table over the memory $`N`; and when the markers name their operands in
strictly ascending order, so each operand at most once. A call with no
markers carries none that is wrong. The example after it checks that a
call to a declaration of one parameter may mark its second operand, and
rejects a marker on its first, on an integer, on an operand it does not
pass, on a pointer of another memory, and markers out of order or twice.
:::

:::readable Koan.Core.layoutOver_some Koan.Core.layoutArg?_eq Koan.Core.markedLayout?_eq Koan.Core.markedLayout?_writable Koan.Core.Ty.sigAttrsAllowed_writable (fingerprint := "13583781721656646194")
*Lemmas: an allowed marker can be written.* A marker that names a layout
of the table names some layout, and attributes that name the layout $`L`
through the marker $`w` are exactly $`[w(@L)]`. So every list of
attributes the rule allows can be written as text: an extension marker is
a word, and `byval(@L)` and `sret(@L)` are a word applied to a symbol.
This is the core's case of the law that the text can print every valid
signature.
:::
