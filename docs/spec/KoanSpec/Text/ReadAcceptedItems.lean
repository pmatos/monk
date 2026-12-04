import VersoManual
import Koan.Text.ReadAcceptedItems
import Koan.Text.Decode
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on accepted items, which renders
`Koan.Text.ReadAcceptedItems` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Accepted items: readable blocks" =>

:::moduleDocs (fingerprint := "5637411093283600593")
:::

:::readable Koan.Text.readDialectName_writable Koan.Text.readTarget_writable Koan.Text.readDialects_writable (pin := Koan.Text.readDialectName) (pin := Koan.Text.readDialects) (fingerprint := "6141700804342050159")
*Theorems: the names of a dialect set as read are words.* For every list
of tokens that can be written, the reader of a dialect's name gives a
word, since it reads a word token, and the reader of a dialect set gives
words only: the name after `dialects`, and each name after a comma, at the
start of a module or of a body of items. Each leaves tokens that can be
written.
Reading the target header consumes at most two writable tokens.
:::

:::readable Koan.Text.readLayout_writable (pin := Koan.Text.readLayout) (fingerprint := "6054548646648425891")
*Theorem: the entries of a layout as read are types.* For every list of
tokens that can be written, the reader of a data layout gives entries
written as types, and leaves tokens that can be written.
:::

:::readable Koan.Text.readParam_writable Koan.Text.readMoreParams_writable Koan.Text.readParams_writable Koan.Text.readResult_writable (pin := Koan.Text.readParam) (pin := Koan.Text.readMoreParams) (pin := Koan.Text.readParams) (pin := Koan.Text.readResult) (pin := Koan.Text.ReadsWritable) (fingerprint := "6873085163803845973")
*Theorems: parameters and results as read can be written.* For every list
of tokens that can be written, the reader of a parameter gives a
definition that can be written and attributes that can each be written,
and so do the readers of further parameters and of an item's parameters
for each parameter they give. The reader of a result gives a type written
as a type and attributes that can each be written. Each leaves tokens that
can be written.
:::

:::readable Koan.Text.readItemName_writable (fingerprint := "13733410405762534683")
Reading an optional `export` and an item symbol consumes only those tokens.
The remaining tokens can still be written.
:::

:::readable Koan.Text.readItems_writable (pin := Koan.Text.readItems) (pin := Koan.Text.readItem) (pin := Koan.Text.ReadsWritable) (pin := Koan.Text.SItem.Writable) (pin := Koan.Text.SBody.Writable) (pin := Koan.Text.decodeItem) (fingerprint := "12295841962120963913")
*Theorem: items as read can be written.* For every list of tokens
$`\mathit{ts}`, at the top of the module or inside the body of an item,
the {ref "The-koan-specification--Text-format--Reading-the-grammar"}[reader of items]
{ref "The-koan-specification--Text-format--What-the-grammar-accepts"}[gives],
on $`\mathit{ts}`, that each item it reads can be written: each of its
parameters can be written, each of its result types is written as a
type, each of its attributes can be written, and its body can be written,
at any depth.

The reader of items and the reader of one item call one another, for the
items inside a body, so the proof shows what each gives, together, by
induction that follows their own recursion, as for blocks. Case by case:

* at the top of the module, the word `locs` ends the items, and nothing is
  read;
* when the next token is a word, other than `locs` at the top of the
  module, that word is an item's kind: the reader reads that item and then
  the items after it, and each of the two gives that what it reads can be
  written;
* when the next token is not a word, there is no item, and the reader
  reads nothing;
* the reader of one item reads its symbol, `(`, its parameters with the
  reader of parameters, or none, `)`, its results after `->` with the
  reader of results, or none, its attributes with the reader of
  attributes, which gives that each can be written, `{`, its body and `}`; a
  body that starts with a word holds a dialect set, whose names are words,
  and items, which the case of the reader of items gives can be written;
  any other body holds blocks that can be written, by the theorem of the
  previous section;
* an item without its symbol is an error.

Nothing is asked of an item's kind or its symbol: decoding accepts only a
`func`, a `module`, an `aggregate`, a `global`, an `extern` item and an
item of a dialect's kind, whatever their symbol. An item of a dialect's kind keeps
its attributes, and an aggregate's layout and a global are decoded from
their own, so they are asked to be written.
:::
