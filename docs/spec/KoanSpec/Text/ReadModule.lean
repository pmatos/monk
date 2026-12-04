import VersoManual
import Koan.Text.ReadModule
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the module read back, which renders
`Koan.Text.ReadModule` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "The module read back: readable blocks" =>

:::moduleDocs (fingerprint := "13625783301444836968")
:::

:::readable Koan.readDialectName_reads Koan.readDialects_reads (pin := Koan.Text.readDialectName) (pin := Koan.Text.readDialects) (pin := Koan.dialectsTokens) (fingerprint := "15377837692738789044")
*Theorems: a dialect set reads back.* The reader of a dialect's name reads
the token $`\mathsf{word}~x` as $`x`, before any token. The reader of a
dialect set reads the tokens of a set as the set, before any token but a
comma and the word `dialects`: an empty set has no tokens, and the reader
reads none, since what follows is not `dialects`; a set of names is
`dialects`, its first name, and each other name after a comma, which the
reader of a list reads until no comma follows.
:::

:::readable Koan.readLayout_reads (pin := Koan.Text.readLayout) (pin := Koan.layoutTokens) (fingerprint := "7155054197730730541")
*Theorem: a data layout reads back.* The reader of a data layout reads the
tokens of a layout as what its entries write, each at a position that
erases to zero, before any token but a comma, `(` and the word `layout`:
an empty layout has no tokens, and the reader reads none, since what
follows is not `layout`; any other is `layout`, its first entry's type, and
each other entry's type after a comma, which the reader of a list reads
until no comma follows. An entry writes a type, so the reader of types
reads it back.
:::

:::readable Koan.Item.kind Koan.Item.tokens_eq Koan.head_items Koan.isDialectWord_not_reserved Koan.Item.TypesWritable Koan.Item.TypesWritableList Koan.Item.typesWritableList_iff Koan.itemsEnd (pin := Koan.Item.tokens) (pin := Koan.Func.types) (pin := Koan.DialectItem.types) (fingerprint := "1279353211024011945")
*Definitions: an item's kind, and the types it writes.* The kind of an
item is `func` for a function, `module` for a nested module, `aggregate`
for an aggregate's layout, `global` for a global, `extern` for an external
declaration, and its own kind for an item of a dialect's kind, and the
tokens of an item start with $`\mathsf{word}` of its kind.
So the tokens of a list of items, then more tokens, start with the word
`func`, the word `module`, the word `aggregate`, the word `global`, the word
`extern` or a word of a dialect, or,
when the list is empty, as the tokens after it do. An item
writes its types as types when, for a function $`f`, $`\mathrm{tyattr}(t)`
is written as a type for each type $`t` of $`\mathrm{types}(f)`, every type
that the text of $`f` states; for a nested module, when each of its items
does, at any depth; and, for an item $`i` of a dialect's kind, when its
kind is a word of a dialect and $`\mathrm{tyattr}(t)` is written as a type
for each $`t` of $`\mathrm{types}(i)`; an aggregate's layout always does,
since its types are written inside its attributes, and so does a global,
which writes no type; and an external declaration $`e` does when
$`\mathrm{tyattr}(t)` is written as a type for each type $`t` that the
function whose header it writes states. A word of a dialect holds a `.`, so
it is neither `dialects`, `locs` nor `layout`, and an item of a dialect's
kind is never read as a dialect set, a data layout or the location table. A list of items ends at the word `locs` at the top of a
module, and at `}` in the body of an item.
:::

:::readable Koan.Item.reads Koan.Item.readsList (pin := Koan.Text.readItems) (pin := Koan.Text.readItem) (pin := Koan.Item.tree) (fingerprint := "4259101453314528311")
*Theorems: an item, and a list of items, read back.* For every dialect
with a {ref "The-koan-specification--Text-format--Grammar"}[text format]:

* for every item that writes its types as types, the reader of an item
  {ref "The-koan-specification--Text-format--The-grammar-step"}[reads] its
  tokens after its kind as its tree, up to positions, before any token;
* for every list of items each of which writes its types as types, the
  reader of items reads their tokens, one after the other, as their trees,
  up to positions, before the word `locs` at the top of a module, or
  before `}` in the body of an item.

A function, and an item of a dialect's kind, read back by the theorems of
the previous section, and so do an aggregate's layout and a global, as
the items of kind `aggregate` and `global` that write them, and an
external declaration, as the header of the function with no blocks that
it writes, read after the kind `extern` and its optional `nocallback` word. A nested
module reads back as its symbol, `(`, no parameters since `)` follows, `)`,
no results and no attributes since `{` follows, `{`, then its body: no
blocks when `}` follows, which is the tree of a module with no dialect set
and no items, and otherwise its dialect set and its items, which start with
a word, read by the reader of a dialect set and the reader of items; then
`}`. The two theorems call one another, and are proved together by
induction on the items.
:::

:::readable Koan.readModule_tokens (pin := Koan.Text.readModule) (pin := Koan.Module.tokens) (pin := Koan.Item.TypesWritable) (pin := Koan.LocTable.InLimits) (fingerprint := "2000257317291256629")
*Theorem: the grammar step reads a module's tokens as its tree.* For every
dialect with a text format and every
module $`m` such that:

* each item of $`m` writes its types as types, at any depth, and
* the location table of $`m` is
  {ref "The-koan-specification--Abstract-syntax--Locations"}[within limits],

on any tokens that hold the
{ref "The-koan-specification--Text-format--Lexing-printed-text"}[tokens of $`m`]
and then $`\mathsf{eof}`, at any positions, the reader of a module gives a
tree $`s` that
{ref "The-koan-specification--Text-format--The-tree-that-the-grammar-reads"}[erases]
to the tree of $`m`:

$$`\begin{aligned} & \mathrm{toks}(\mathit{ts}) = \mathrm{tokens}(m)~\mathsf{eof} \implies \\ & \exists\, s.\ \mathrm{readmodule}(\mathit{ts}) = \mathsf{ok}(s) \\ & \quad \wedge\ \mathrm{erase}(s) = \mathrm{tree}(m) \end{aligned}`

Here $`\mathrm{readmodule}` is the reader of a module. This is the second
step of the round trip. The reader reads the dialect set first, which the
word `layout`, an item's kind, `func`, `module`, `aggregate`, `global`,
`extern` or a word of a dialect, or
the table's `locs` ends,
then the data layout, which an item's kind or `locs` ends. Of all the readers,
only the readers of types and of lines and columns reject a token of the
right kind, and the two conditions cover them. Being within limits also
bounds the location references, which no reader checks.
:::

:::readable Koan.Item.WellFormed.typesWritable Koan.Item.WellFormed.typesWritableList Koan.Module.WellFormed.readModule_tokens (pin := Koan.Module.WellFormed) (pin := Koan.Func.WellFormed) (pin := Koan.Item.WellFormed) (fingerprint := "17805998000694094698")
*Theorem: the grammar step for a well-formed module.* For every dialect
with signatures and a text format, every
{ref "The-koan-specification--Text-format--Round-trips"}[well-formed]
module $`m` and all tokens $`\mathit{ts}` that hold the tokens of $`m` and
then $`\mathsf{eof}`, at any positions, the reader of a module gives a tree
that erases to the tree of $`m`. A well-formed item, and so each item of a
list of well-formed items, writes each type as a type, an external
declaration since the function whose header it writes is well formed, and the location
table of a well-formed module is
{ref "The-koan-specification--Abstract-syntax--Locations"}[within limits].
:::

:::readable Koan.Module.WellFormed.read_print (pin := Koan.Text.lex) (pin := Koan.Module.print) (fingerprint := "18188986405674043927")
*Theorem: the first two steps read a well-formed module's text as its
tree.* For every dialect with signatures and a text format and every
well-formed module $`m`, the
{ref "The-koan-specification--Text-format--The-parser"}[lexer] reads the
{ref "The-koan-specification--Text-format--The-canonical-printer"}[printed text]
of $`m` as some tokens, and the reader of a module reads those tokens as a
tree that erases to the tree of $`m`:

$$`\begin{aligned} \exists\, \mathit{ts}, s.\ & \mathrm{lex}(\mathrm{print}(m)) = \mathsf{ok}(\mathit{ts}) \\ \wedge\ & \mathrm{readmodule}(\mathit{ts}) = \mathsf{ok}(s) \\ \wedge\ & \mathrm{erase}(s) = \mathrm{tree}(m) \end{aligned}`

The {ref "The-koan-specification--Text-format--Writable-tokens"}[first step]
gives the tokens of $`m`, then $`\mathsf{eof}`, and the theorem above
reads them.
:::

:::readable Koan.Module.Valid.read_print (pin := Koan.Module.Valid) (fingerprint := "4199481889274197579")
*Theorem: the first two steps read a valid module's text as its tree.* For
every dialect with signatures, validation rules and a text format whose
text is {ref "The-koan-specification--Text-format--Grammar"}[lawful], and
every {ref "The-koan-specification--Validation--The-general-rules"}[valid]
module $`m`, the lexer reads the printed text of $`m` as some tokens, and
the reader of a module reads those tokens as a tree that erases to the tree
of $`m`. Every valid module of such a dialect is
{ref "The-koan-specification--Text-format--Round-trips"}[well formed].
:::
