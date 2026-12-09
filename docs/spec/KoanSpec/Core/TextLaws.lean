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

:::moduleDocs (fingerprint := "5780759260614338273")
:::

:::readable Koan.Core.Op.decode_encode Koan.Core.Op.encode_decode (pin := Koan.Core.Op.sig) (pin := Koan.Core.Op.returnTypes) (fingerprint := "16843338717958734387")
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
core dialect, so its text is lawful, for all its ops and every type, and
the proofs about the parser use this proof for core modules. With it, every
{ref "The-koan-specification--Validation--The-general-rules"}[valid] core
module is
{ref "The-koan-specification--Text-format--Round-trips"}[well formed], so
the round trip covers every valid core module.
:::
