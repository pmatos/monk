import VersoManual
import Koan.Text.Read
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on reading the grammar, which renders
`Koan.Text.Read` (ADR-2026-11-05-2012). Each block explains declarations of
that module and pins their fingerprint; the build fails when the Lean
changes under it.
-/

#doc (Manual) "Reading the grammar: readable blocks" =>

:::moduleDocs (fingerprint := "1610474567955536760")
:::

:::readable Koan.Text.After Koan.Text.Read Koan.Text.Read1 Koan.Text.After.here Koan.Text.After.next Koan.Text.After.then (fingerprint := "13243265687461607318")
*Definition: what a reader returns.* A reader takes the tokens that are
left, and returns what it read with the tokens after it, or the first
error. The tokens after it are a suffix of the tokens it was given, never
more, and a reader that reads at least one token returns strictly fewer.
The three helpers say so for reading nothing, for a token read by hand, and
for one reader after another. These bounds are what make the readers, which
call one another, end.
:::

:::readable Koan.Text.fail Koan.Text.expect Koan.Text.keyword Koan.Text.readMore (fingerprint := "7141021883767871416")
*Definition: the readers that the others are built from.* A reader that
expects one thing and finds a token $`t` fails at the position of $`t`,
with the reason "expected" the thing, "found" $`t`. Every list of tokens
ends with $`\mathsf{eof}`, so there is always a token to blame; on no
tokens at all, the reader fails at line 1, column 1, having "found the end
of the text". The
reader of one token, such as `(`, reads it or fails; the reader of a
keyword, such as `to`, reads that word. The reader of the rest of a list
reads a comma and an element with a given reader, as long as a comma
follows: the elements after the first of a list separated by commas.
:::

:::readable Koan.Text.readAttr Koan.Text.readAttrArgs Koan.Text.readMoreAttrArgs Koan.Text.readType Koan.Text.Tok.startsAttr Koan.Text.readAttrs (fingerprint := "15579489777891377797")
*Definition: reading attributes and types.* An attribute is a word
followed by `(`, which is the word applied to the attributes that follow,
up to `)` and separated by commas; or a word, an integer, a float literal,
a string or a symbol, which is that attribute; or else an error, "expected an
attribute". In an applied attribute, a token other than a comma or `)`
after an argument is an error.

A type is read in the same way, but only from a word or a word applied to
attributes; anything else is an error, "expected a type". The reader of
the attributes of an op or an item reads attributes, each with its
position, as long as the next token is a word, an integer, a float
literal, a string or a symbol.
:::

:::readable Koan.Text.readDefType Koan.Text.readDef Koan.Text.readDefs (fingerprint := "9060186032091354583")
*Definition: reading definitions.* A definition is a value token, then
`:`, then a type, and is read with the positions of the value and of the
type. A list of definitions is one or more of them, separated by commas.
:::

:::readable Koan.Text.readSuccArgs Koan.Text.readSucc Koan.Text.readMoreOperands Koan.Text.readOperands Koan.Text.readOpLoc (fingerprint := "2672483505406208771")
*Definition: reading operands, successors and the location reference.* A
successor is a label, followed, when `(` follows it, by one or more values
that it passes, separated by commas, and `)`. An op's operands
and successors are read together, separated by commas: first the operands,
each a value with its position, as long as a comma and a value follow;
then the successors. An op may have operands only, successors only, both
or neither. Last comes the op's location reference; any other token there
is an error, "expected the op's location reference".
:::

:::readable Koan.Text.readKind Koan.Text.readBlocks Koan.Text.readOps Koan.Text.readOpWithResults Koan.Text.readOpBody Koan.Text.readRegions (fingerprint := "11977803840011828659")
*Definition: reading blocks, ops and regions.* These readers call one
another, since an op may own regions:

* Blocks are read as long as a label follows: the label, then its
  arguments in parentheses when `(` follows, then `:`, then its ops.
* Ops are read as long as one starts: with a value, the first of its
  results, or with a word, the name of an op without results.
* An op with results reads its definitions, separated by commas, then `=`,
  then its name, a word.
* The rest of an op is its attributes, then its operands and successors,
  then its regions, then its location reference.
* Regions are read as long as `{` follows: the region's kind, then its
  blocks, then `}`. A word right after the `{` is the region's kind, and
  no word there is the core's kind; a block starts with a label, so the
  two never meet.
:::

:::readable Koan.Text.readDialectName Koan.Text.readDialects (fingerprint := "1144038730540715705")
*Definition: reading a dialect set.* When the tokens start with the word
`dialects`, the set is the word after it, then each word after a comma, as
long as a comma follows; a token after `dialects` or after a comma that is
not a word is an error, "expected the name of a dialect". Otherwise the set
is empty, and nothing is read. A set starts a module, and a body of items
(ADR-2026-11-10-1510). A set that names no dialect is not written, so this
reads nothing of it.
:::

:::readable Koan.Text.readLayout Koan.Text.readTarget (pin := Koan.Text.readType) (fingerprint := "1348219911750351528")
*Definition: reading a data layout.* When the tokens start with the word
`layout`, the layout is the type after it, with its position, then each
type after a comma, as long as a comma follows; each entry is read as a
type, a word or a word applied to attributes, and decoding says whether it
is an entry. Otherwise the layout is empty, and nothing is read. A layout
follows a module's dialect set, and a body of items has none.
The reader consumes `target` and a quoted string together. With any other
next token, the word is left for the item grammar.
:::

:::readable Koan.Text.readParam Koan.Text.readMoreParams Koan.Text.readParams Koan.Text.readResult (fingerprint := "2539994260770554853")
*Definition: reading parameters and results.* A parameter is a definition,
then the attributes after it. An item's parameters are `...` alone, or one
or more parameters separated by commas, which may end in `, ...`; the
reader keeps the position of the `...`. A result is a type, then the
attributes after it.
:::

:::readable Koan.Text.itemModifier Koan.Text.readItemName Koan.Text.readItems Koan.Text.readItem (fingerprint := "17597446198367261839")
*Definition: reading items.* Items are read as long as a word, the item's
kind, follows; at the top of the module, the word `locs` starts the
location table instead. Only the kind `func` may be followed by `export`.
Its presence selects exported linkage. Its absence selects internal linkage. Only the kind `extern` may be followed
by `nocallback`, which records the declaration’s promise.
The reader then expects the symbol, followed by its
parameters in parentheses, which may be none, then, when `->` follows, one
or more results separated by commas, then its attributes, then its
body in braces. The attributes read with the last result start the item's
attributes. The body is a dialect set and items when it starts with a
word, and blocks otherwise.
:::
