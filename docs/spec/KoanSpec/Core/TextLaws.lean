import VersoManual
import Koan.Core.TextLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the lawful text of the core dialect,
which renders `Koan.Core.TextLaws` (ADR-2026-11-05-2012). Each block states
theorems of that module in words and pins their fingerprint; the build
fails when the Lean changes under it.
-/

#doc (Manual) "The core dialect's text is lawful: readable blocks" =>

:::moduleDocs (fingerprint := "1532179680991190927")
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

:::readable Koan.Core.Op.decode_encode Koan.Core.Op.encode_decode (pin := Koan.Core.Op.sig) (pin := Koan.Core.Op.returnTypes) (fingerprint := "10631498436910321664")
*Theorems: every core op instance reads back from its spelling, and only
from it.* For every core op instance $`o`, valid or not:

$$`\begin{aligned} \mathrm{decodeop}(&\mathrm{opname}(o), \mathrm{opattrs}(o), \\ &\mathrm{sig}(o), \mathrm{ret}(o)) = o \end{aligned}`

where $`\mathrm{sig}(o)` and $`\mathrm{ret}(o)` are its operand and result
types, from the
{ref "The-koan-specification--Abstract-syntax--Core-signatures"}[core signatures].
And for every name $`n`, attributes $`a^*` and types $`t^*` and $`r^*`, if
$`\mathrm{decodeop}(n, a^*, t^*, r^*) = o`, then
$`\mathrm{opname}(o) = n`, $`\mathrm{opattrs}(o) = a^*`,
$`\mathrm{sig}(o) = t^*` and $`\mathrm{ret}(o) = r^*`.

These are the first two laws of a lawful text for the core dialect. The
proofs go op by op, for every width, flag, predicate, float format,
float constant, float op of arithmetic, bit cast, conversion from or to
an integer and between formats, pointer offset at every memory, field
address of every symbol, field and memory, with and without an index,
address of a global of every symbol and memory, allocation of every kind, type, count and alignment, load and store of
an integer, a pointer or a float of every ordering, width, format,
alignment and memory, copy and move of every ordering, width and memory,
fill of every ordering, widths and memory, exposure of a pointer and
turning of an integer back into one at every memory and width, and list
of types. A float constant reads back because its one spelling
reads back as its bits:
$`\mathrm{decodelit}_{e,m}(\mathrm{floatlit}_{e,m}(v)) = v`.
:::

:::readable Koan.Core.Op.name_isWord Koan.Core.Pred.name_isWord Koan.Core.FPred.name_isWord Koan.Core.Attr.allWritable_append Koan.Core.FastMath.attrs_writable Koan.Core.Op.attrs_writable (pin := Koan.isWord) (fingerprint := "122983756265250888")
*Theorems: core ops are written as tokens.* For every core op instance
$`o`, $`\mathrm{opname}(o)` is a word and every attribute of
$`\mathrm{opattrs}(o)` can be written; and the name of every predicate,
an integer one or a float one, is a word. The words of the fast-math
flags can be written, and so can two lists of attributes that can, one
after the other. With the
{ref "The-koan-specification--Text-format--The-core-types-in-text-are-lawful"}[previous section],
which proves that every valid core type is written as a type, these are
the last three laws: what the core dialect writes fits the grammar.
:::

:::readable Koan.Core.lawfulDialectText Koan.Core.validIsWellFormed (pin := Koan.instLawfulDialectTextCoreDialect) (fingerprint := "6451230284524282571")
*Theorems: the core dialect's text is lawful, and every valid core module
is well formed.* The theorems above are the seven laws of a
{ref "The-koan-specification--Text-format--Grammar"}[lawful text] for the
core dialect, so its text is lawful, for all 54 ops and every type, and
the proofs about the parser use this proof for core modules. With it, every
{ref "The-koan-specification--Validation--The-general-rules"}[valid] core
module is
{ref "The-koan-specification--Text-format--Round-trips"}[well formed], so
the round trip covers every valid core module.
:::
