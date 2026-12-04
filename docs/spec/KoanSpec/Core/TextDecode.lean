import VersoManual
import Koan.Core.TextDecode
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on reading back the core's integer ops,
which renders `Koan.Core.TextDecode` (ADR-2026-11-05-2012). Each block states
theorems of that module in words and pins their fingerprint; the build
fails when the Lean changes under it.
-/

#doc (Manual) "Integer ops read back: readable blocks" =>

:::moduleDocs (fingerprint := "12796856318320319262")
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
