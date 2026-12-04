import VersoManual
import Koan.Core.TextAttrLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Core attribute decoding laws" =>

:::moduleDocs (fingerprint := "1370168746629147141")
:::

:::readable Koan.Core.decodeWrap_attrs Koan.Core.attrs_of_decodeWrap Koan.Core.attrs_of_decodeExact (pin := Koan.Core.WrapFlags.attrs) (pin := Koan.Core.decodeWrap) (pin := Koan.Core.decodeExact) (fingerprint := "9332845701646075791")
*Theorems: flags read back from their spelling, and only from it.* With
$`\mathrm{flags}`, $`\mathrm{decodeflags}` and $`\mathrm{decodeexact}` of
the {ref "The-koan-specification--Text-format--The-core-dialect-in-text"}[previous section]:

* for all flags $`\mathit{fl}` of $`\mathsf{add}`, $`\mathsf{sub}` or
  $`\mathsf{mul}`, $`\mathrm{decodeflags}(\mathrm{flags}(\mathit{fl})) = \mathit{fl}`;
* for every list of attributes $`a^*`, if
  $`\mathrm{decodeflags}(a^*) = \mathit{fl}` then
  $`\mathrm{flags}(\mathit{fl}) = a^*`;
* for every list of attributes $`a^*`, if
  $`\mathrm{decodeexact}(a^*) = \mathit{ex}` then $`a^*` is `exact` when
  $`\mathit{ex}` is set, and $`\epsilon` when it is not.

The proofs of the laws for $`\mathsf{add}` to $`\mathsf{udiv}` use them.
:::

:::readable Koan.Core.find_pred_name Koan.Core.name_of_find_pred (pin := Koan.Core.Pred.name) (pin := Koan.Core.Pred.all) (fingerprint := "4453293671613168267")
*Theorems: a predicate is found by its name, and only by it.* For every
predicate $`p`, looking $`\mathrm{name}(p)` up in the list of the ten
predicates finds $`p`; and for every string $`s`, a predicate found by
looking $`s` up has the name $`s`. The proofs of the laws for
$`\mathsf{icmp}` use them.
:::

:::readable Koan.Core.constAttr_of_ne_one Koan.Core.bitVec_one_cases (pin := Koan.Core.constAttr) (fingerprint := "6416520818879163981")
*Theorems: the two cases of a constant.* For every width $`W \neq 1` and
every $`W`-bit value $`v`, $`\mathrm{constattr}_W(v)` is the integer $`v`
read as signed; and every 1-bit value is 1 or 0. They split the proofs for
$`\mathsf{const}` into its two spellings.
:::

:::readable Koan.Core.binWidth_eq Koan.Core.binOp_eq Koan.Core.bare_eq Koan.Core.decodeCast_eq Koan.Core.plainBinOps_lookup (pin := Koan.Core.binWidth) (pin := Koan.Core.bare) (pin := Koan.Core.decodeCast) (pin := Koan.Core.plainBinOps) (fingerprint := "10802874382417787695")
*Theorems: what each step of reading an op back accepts.* Each says that a
helper of $`\mathrm{decodeop}` succeeds only on the shape it reads:

* if $`\mathrm{width}(t^*, r^*) = A`, then $`t^* = \mathsf{i}A~\mathsf{i}A`
  and $`r^* = \mathsf{i}A`;
* an op read from its width and flags, as $`\mathsf{add}` and
  $`\mathsf{sdiv}` are, has two operands $`\mathsf{i}A`, one result
  $`\mathsf{i}A`, and flags read from its attributes;
* an op read without attributes was given none;
* a width change was read from no attributes, one operand type
  $`\mathsf{i}M` and one result type $`\mathsf{i}N`, as the width change
  from $`M` to $`N`;
* each of the eight ops $`\mathsf{srem}` to $`\mathsf{ashr}`, found by a
  name, has that name, no attributes, the operand types
  $`\mathsf{i}A~\mathsf{i}A` and the result type $`\mathsf{i}A` at every
  width $`A`.

They are the steps of the proof that an op reads back only from its own
spelling.
:::

:::readable Koan.Core.decodePtrAdd_eq (pin := Koan.Core.decodePtrAdd) (fingerprint := "3528587404333352082")
*Theorem: a pointer offset decodes only from its own spelling.* If
$`\mathtt{ptradd}` decodes from the attributes $`a^*` and the types
$`t^*` and $`r^*`, the op it gives is written $`\mathtt{ptradd}`, has no
attributes, so $`a^*` is empty, and has the operand and result types
$`t^*` and $`r^*`: a pointer and an integer, and a pointer of the same
memory.
:::
