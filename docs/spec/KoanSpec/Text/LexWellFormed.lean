import VersoManual
import Koan.Text.LexWellFormed
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on writable tokens, which renders
`Koan.Text.LexWellFormed` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Writable tokens: readable blocks" =>

:::moduleDocs (fingerprint := "5888908730789929766")
:::

:::readable Koan.Location.tokens_writable (pin := Koan.Location.numbers) (pin := Koan.Location.refs) (pin := Koan.Location.limit) (fingerprint := "372621972597670203")
*Theorem: a location whose numbers are in range has tokens that can be
written.* For every
{ref "The-koan-specification--Abstract-syntax--Locations"}[location]
$`\mathit{loc}` each of whose numbers, its lines and columns or its
references, is below $`2^{32}`, every token of $`\mathit{loc}` can be
written. Its words, such as `fused` and `at`, are words, and its location
references are below $`2^{32}`.
:::

:::readable Koan.LocTable.InLimits.tokens (pin := Koan.LocTable.InLimits) (pin := Koan.Location.limit) (fingerprint := "5914151483030540098")
*Theorem: a location table within the limits has tokens that can be
written.* For every location table whose keys, and the numbers of whose
locations, are all below $`2^{32}`, every token of the table can be
written.
:::

:::readable Koan.regionBlocks_of_mem (pin := Koan.Operation.regionBlocks) (pin := Koan.Region.allBlocks) (fingerprint := "11856758041425659422")
*Lemma: an op's regions hold blocks below its list.* For every dialect,
op $`o` of a list of ops, and block $`b` of the regions of $`o` at any
depth, $`b` is among the blocks of the regions of the list's ops, at any
depth. It lets the proofs below go down from a list of ops into one op.
:::

:::readable Koan.Func.WellFormed.def_tokens Koan.Func.WellFormed.defs_tokens (pin := Koan.Func.WellFormed) (pin := Koan.Func.defs) (fingerprint := "1465734579135310947")
*Theorems: the definitions of a well-formed function have tokens that can
be written.* For every dialect with
{ref "The-koan-specification--Abstract-syntax--Dialects"}[signatures] and
a {ref "The-koan-specification--Text-format--Grammar"}[text format], and
every {ref "The-koan-specification--Text-format--Round-trips"}[well-formed]
function $`f`:

* every value that $`f` defines, as a parameter, a block argument or an
  op's result, at any depth, has a definition whose tokens can be written;
* so does every list of such definitions.

A well-formed function names each value with a name and states each type
as a type that can be written.
:::

:::readable Koan.Func.WellFormed.isName_of_typeOf (pin := Koan.Func.typeOf) (fingerprint := "3773034206996487452")
*Theorem: a value of a well-formed function is a name.* For every dialect
with signatures and a text format, every well-formed function $`f`, and
every name $`x` to which $`f` gives a type, $`x` is a name: $`f` gives a
type only to the values it defines. An op's operands are such values, so
their uses can be written.
:::

:::readable Koan.Func.WellFormed.rhs_tokens Koan.Func.WellFormed.lhs_tokens (pin := Koan.Func.OpWellFormed) (fingerprint := "3482886405870411996")
*Theorems: the two halves of an op of a well-formed function have tokens
that can be written.* For every dialect with signatures and a text format,
and every well-formed function $`f`:

* for every op $`o` that is well formed in $`f`, the tokens of its name,
  attributes, operands and successors can be written. Its name is a word,
  its attributes can be written, its operands have the types its
  signature asks, so $`f` defines them, and its successors' labels and
  arguments are names;
* for every list of definitions that $`f` defines, the tokens of the
  definitions and $`\texttt{=}` can be written, or no tokens when the list
  is empty.
:::

:::readable Koan.Func.WellFormed.blocks_tokens Koan.Func.WellFormed.ops_tokens Koan.Func.WellFormed.op_tokens Koan.Func.WellFormed.regions_tokens (pin := Koan.Block.allBlocks) (pin := Koan.Func.allBlocks) (pin := Koan.Func.allOps) (pin := Koan.Operation.regionBlocks) (pin := Koan.Region.allBlocks) (pin := Koan.Func.OpWellFormed) (pin := Koan.Location.limit) (fingerprint := "3324233543518590017")
*Theorems: the blocks, ops and regions of a well-formed function have
tokens that can be written.* For every dialect with signatures and a text
format, and every well-formed function $`f`:

* every list of blocks whose blocks, at any depth, are blocks of $`f` has
  tokens that can be written;
* every list of ops of $`f` whose results $`f` defines, and the blocks of
  whose regions, at any depth, are blocks of $`f`, has tokens that can be
  written;
* so does every single op of $`f` whose results $`f` defines and the
  blocks of whose regions are blocks of $`f`;
* every list of regions whose blocks, at any depth, are blocks of $`f`,
  and each of which names its kind, if any, by a word, has tokens that can
  be written.

They are proved together, since ops hold regions, which hold blocks of
ops. An op's location reference is below $`2^{32}`, since the op is well
formed, and the kinds of its regions are words, since $`f` is.
:::

:::readable Koan.Func.WellFormed.tokens (pin := Koan.Func.WellFormed) (fingerprint := "9890407664682727037")
*Theorem: a well-formed function has tokens that can be written.* For
every dialect with signatures and a text format, every token of every
well-formed function can be written: `func`, its symbol, its parameters
with their attributes and `...`, its result types, which are written as
types, with their attributes, and its blocks.
:::

:::readable Koan.DialectItem.tokens_writable (pin := Koan.DialectItem.tokens) (fingerprint := "5654670638386579230")
*Theorem: the tokens of an item with an empty body can be written.* Every
token of an item written with the one production and an empty body can be
written when its kind is a word, its parameters' names are names, each type
it states is written as a type, and its attributes can be written.
:::

:::readable Koan.Aggregate.WellFormed.attrs Koan.Aggregate.WellFormed.tokens (pin := Koan.Aggregate.WellFormed) (pin := Koan.Aggregate.attrs) (fingerprint := "14958156915377573090")
*Theorems: a well-formed aggregate's layout can be written.* The attributes
of a well-formed layout can be written: `memory`, `size`, `align` and
`field` are words, and each field's type is written as a type. So every
token of the item that writes it can be written: its kind `aggregate` is a
word, and it has no parameters or results.
:::

:::readable Koan.DialectItem.WellFormed.tokens (pin := Koan.DialectItem.WellFormed) (pin := Koan.DialectItem.tokens) (fingerprint := "3859235121107263953")
*Theorem: a well-formed item of a dialect's kind has tokens that can be
written.* For every dialect with a text format, every token of a
well-formed item of a dialect's kind can be written: its kind is a word,
since a word of a dialect is one, the definitions of its parameters can be
written, its result types are written as types, and its attributes can be
written.
:::

:::readable Koan.dialectsTokens_writable Koan.targetTokens_writable Koan.layoutTokens_writable Koan.Item.WellFormed.tokens Koan.Item.WellFormed.tokensList Koan.Global.tokens_writable Koan.Module.WellFormed.tokens_writable (pin := Koan.Module.WellFormed) (pin := Koan.Item.WellFormed) (fingerprint := "3252183340970658001")
*Theorems: well-formed items and modules have tokens that can be written.*
For every dialect with signatures and a text format:

* every token of a dialect set whose names are words can be written;
* every token of every data layout can be written: `layout` is a word, and
  each entry writes a type;
* every token of a well-formed item can be written, and so can every token
  of a list of well-formed items: a function, an item of a dialect's kind
  and an aggregate's layout by the theorems above, a global since every
  attribute it writes can be written and `global` is a word, an external
  declaration since `extern` is a word and the rest of its tokens are those
  of a well-formed function's header with no blocks, and a nested module
  since its dialect set names words and its items are well formed, at any
  depth;
* every token of every well-formed module can be written. A well-formed
  module names its dialects by words, has a data layout whose tokens can
  always be written, has well-formed items, and has a location table within
  the limits.
The target word and every quoted target string are writable.
:::

:::readable Koan.Module.WellFormed.lex_print (fingerprint := "9909174833547767056")
*Theorem: the printed text of a well-formed module lexes to its tokens.*
For every dialect with signatures and a text format, and every
well-formed module $`m`, the lexer reads the printed text of $`m` without
error, and gives the tokens of $`m`, then $`\mathsf{eof}`, positions aside:

$$`\overline{\mathrm{lex}(\mathrm{print}(m))} = \mathrm{tokens}(m)~\mathsf{eof}`

This is the
{ref "The-koan-specification--Text-format--Ops___-functions-and-the-module"}[lexing theorem]
with its condition met.
:::

:::readable Koan.Module.Valid.lex_print (fingerprint := "11223802780091670655")
*Theorem: the printed text of a valid module lexes to its tokens.* For
every dialect with signatures,
{ref "The-koan-specification--Validation--Scope-and-symbols"}[validation rules]
and a lawful text format, and every
{ref "The-koan-specification--Validation--The-general-rules"}[valid] module
$`m`:

$$`\overline{\mathrm{lex}(\mathrm{print}(m))} = \mathrm{tokens}(m)~\mathsf{eof}`

Every valid module of such a dialect is
{ref "The-koan-specification--Text-format--Round-trips"}[well formed], so
the previous theorem applies. The
{ref "The-koan-specification--Text-format--The-core-dialect___s-text-is-lawful"}[core dialect's text is lawful],
so this holds for every valid core module.
:::
