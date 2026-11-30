import VersoManual
import Koan.Text.LayoutLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the data layout's text, proved, which
renders `Koan.Text.LayoutLaws` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "The data layout's text, proved: readable blocks" =>

:::moduleDocs (fingerprint := "6146813699108964703")
:::

:::readable Koan.MemLayout.number_ofNat Koan.MemLayout.le_of_number (fingerprint := "7582467588212651229")
*Theorem: the numbers of an entry.* An integer that writes a natural number
$`n` no larger than the limit reads back as $`n`, and an integer that reads
as a number reads as one no larger than the limit.
:::

:::readable Koan.ByteOrder.decode_word (fingerprint := "8657461726001583992")
*Theorem: a byte order reads back.* The word that writes a byte order reads
back as that byte order.
:::

:::readable Koan.MemLayout.decode_attr (fingerprint := "10971843923635262346")
*Theorem: an entry reads back.* For every entry $`e` whose numbers are
within the limit, decoding what $`e` writes gives $`e` back:

$$`\mathrm{decode}(\mathrm{attr}(e)) = e`
:::

:::readable Koan.MemLayout.decodeTail_le Koan.MemLayout.inLimits_of_decode (fingerprint := "14377548301495297602")
*Theorem: what decodes is within the limit.* An attribute decodes only to
an entry whose numbers, the alignment that it gives included, are within
the limit. So every module that a parser gives has a layout that it can
print and read back.
:::

:::readable Koan.MemLayout.attr_isType (fingerprint := "11240868691839632602")
*Theorem: an entry is written as a type.* What an entry writes is a type of
the grammar: the word `memory` applied to attributes that can be written.
So the reader of types reads it back, and its tokens can be written.
:::

:::readable Koan.Aggregate.number_ofNat Koan.Aggregate.le_of_number Koan.Aggregate.decodeNumber_app Koan.Aggregate.le_of_decodeNumber (fingerprint := "8632926166062938879")
*Theorems: the numbers of a layout.* A natural number within the limit,
$`2^{64} - 1`, is the number that its integer writes, and $`h(N)` writes
$`N` for every word $`h`; a number that an integer, or an attribute,
writes is within the limit.
:::

:::readable Koan.Attr.IsType.typeShaped Koan.Attr.isType_of_typeShaped (fingerprint := "12853114180692908747")
*Theorems: types and the form of a type.* A type has the form of a type,
and an attribute in the form of a type that can be written is a type.
:::

:::readable Koan.Field.decode_attr Koan.Field.wellFormed_of_decode (fingerprint := "11066714520693527255")
*Theorems: a field has one spelling.* A field whose offset and count are
within the limit, and whose type is written as a type and decodes back,
decodes back from what it writes. A field that decodes from an attribute
that can be written has its numbers within the limit, and its type is
written as a type and decodes back, when the dialect's types decode only
from what they write, as a lawful text's do.
:::
