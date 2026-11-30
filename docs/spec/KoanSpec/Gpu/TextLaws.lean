import VersoManual
import Koan.Gpu.TextLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the laws of the text of `gpu`, which
renders `Koan.Gpu.TextLaws` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "The GPU dialect's text is lawful: readable blocks" =>

:::moduleDocs (fingerprint := "13023686890819468728")
:::

:::readable Koan.Gpu.Query.decode_name Koan.Gpu.Query.name_decode Koan.Gpu.Dim.decode_word Koan.Gpu.Dim.word_decode (fingerprint := "7852020145686943027")
*Theorem: the words of the questions and dimensions read back.* Reading
the name of a question gives the question, and a name reads only as the
question it names; the same holds of the word of each dimension.
:::

:::readable Koan.Gpu.Query.name_ne Koan.Gpu.decodeAlloc_attrs Koan.Gpu.decodeAlloc_eq (fingerprint := "3370851917234450979")
*Lemmas: an allocation's text.* No question is named
`gpu.work_group_alloca`. An allocation reads back from its attributes,
since they are those of `alloca` after the kind `global`, which reads back
as `alloca`; and attributes read as an allocation only when they are its
own, at a pointer result of its memory, with no operand.
:::

:::readable Koan.Gpu.Op.decode_encode Koan.Gpu.Op.encode_decode (fingerprint := "3674974204342786086")
*Theorem: an op of `gpu` reads back, and from its own text alone.* Every
op of `gpu` decodes from its name and attributes at its operand and result
types; and an op decodes only from its own name, attributes, operand types
and result types.
:::

:::readable Koan.Gpu.decodeTy_attr Koan.Gpu.attr_decodeTy Koan.Gpu.attr_isType (fingerprint := "12056276172711377719")
*Theorem: the types of `gpu` read back.* Each valid type of `gpu`, a core
type, reads back from what `gpu` writes, a type reads as what was written,
and each valid type is written as a type, as the core's laws give.
:::

:::readable Koan.Gpu.lawfulDialectText Koan.Gpu.instLawfulDialectText (fingerprint := "14858552212653135275")
*Theorem: the text of `gpu` is lawful.* The text of `gpu` over the core
meets the seven laws of a dialect's text: ops and types read back, read
only from their own text, op names are words, attributes can be written,
and valid types are written as types.
:::

:::readable Koan.Gpu.dialectsAll_attrs Koan.Gpu.lawfulDialectName (fingerprint := "13486279410681680142")
*Theorem: `gpu` writes its words under its name.* The words of a question's
attribute name the dialect $`\texttt{gpu}` alone, and those of an
allocation's attributes, the core's type, count and alignment, name no
dialect. So each op name and each dimension of `gpu` is a word of
$`\texttt{gpu}`, and `gpu` has no type of its own and registers no region
kind or kind of item.
:::

:::readable Koan.Gpu.name_new Koan.Gpu.instLawfulDialectTextSum Koan.Gpu.validIsWellFormed Koan.Gpu.printThenParse Koan.Gpu.parseThenPrint Koan.Gpu.print_injective (fingerprint := "8219515644081605144")
*Theorem: the round trip holds for the sum of the core and `gpu`.* The
name $`\texttt{gpu}` is new to the core, whose set is empty, so the sum's
text is lawful with no new assumption. Then every valid module of the sum
is well formed; $`\mathrm{parse}(\mathrm{print}(m)) = m` for every
well-formed module $`m` of the sum, a host module with a device module
included; $`\mathrm{print}(\mathrm{parse}(t)) = t` for every text $`t`
printed from one; and two valid modules of the sum that print the same text
are the same module.
:::
