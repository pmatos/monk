import VersoManual
import Koan.Text.DecodeFuncItem
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on a function's item and an external
declaration decoded back, which renders `Koan.Text.DecodeFuncItem`
(ADR-2026-11-05-2012). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "A function's item and an external declaration decoded back: readable blocks" =>

:::moduleDocs (fingerprint := "8189811652298123332")
:::

:::readable Koan.bind_eq_of (fingerprint := "12224089499088332229")
*Lemma: proof plumbing.* When a step succeeds with $`a`, that step followed
by $`k` is $`k` run on $`a`. The proofs below follow the decoder one step
at a time with it.
:::

:::readable Koan.mapM_decodeType (pin := Koan.Text.decodeType) (fingerprint := "14029362194266024400")
*Theorem: result types decode back.* For every dialect with a
{ref "The-koan-specification--Text-format--Grammar"}[text format], all
types as written $`(a_1, q_1), \dots, (a_n, q_n)` and types
$`t_1, \dots, t_n`: if $`a_i = \mathrm{tyattr}(t_i)` and
$`\mathrm{decodety}(\mathrm{tyattr}(t_i)) = t_i` for each $`i`, then
decoding each $`(a_i, q_i)` with the
{ref "The-koan-specification--Text-format--Decoding"}[decoder of types], in
order, gives $`t_1, \dots, t_n`.
:::

:::readable Koan.Func.WellFormed.decodeFunc_eq (pin := Koan.Text.decodeFunc) (pin := Koan.Func.WellFormed) (fingerprint := "7634424524232338927")
*Theorem: a well-formed function decodes back.* For every dialect with
signatures, validation rules and a text format whose text is lawful, every
{ref "The-koan-specification--Text-format--Round-trips"}[well-formed]
function $`f`, and, as written, parameters that
{ref "The-koan-specification--Text-format--The-tree-that-the-grammar-reads"}[erase]
to the trees of the parameters of $`f`, result types that are
$`\mathrm{tyattr}(t)` for each result type $`t` of $`f` at any positions,
and blocks that erase to the trees of the blocks of $`f`: decoding a
function with the symbol of $`f` from them recovers the parameters, results
and body. The intermediate function has internal linkage, empty attributes and
a fixed parameter list. Decoding the item restores the source linkage,
attributes and variadic flag.

The decoder decodes the result types, builds the scope with the
{ref "The-koan-specification--Text-format--The-decoding-step"}[first pass],
decodes the parameters, and decodes the blocks in that scope with the
{ref "The-koan-specification--Text-format--Blocks-and-ops-decoded-back"}[second pass];
each step succeeds with the part of $`f` that it decodes. The decoder gives
a body of the core's kind, which is the kind of a well-formed function's
body.
:::

:::readable Koan.Func.WellFormed.funcResultAttrs_eq (pin := Koan.Text.funcResultAttrs) (fingerprint := "6654733597995813945")
*Theorem: a function's results' attributes decode back.* For every
well-formed function $`f`, result types as written that are
$`\mathrm{tyattr}(t)` for each result type $`t` of $`f`, attributes for
each result but the last that are, without positions, those of each result
of $`f` but the last, and item attributes that are those of the last
result of $`f`: the attributes of the results decode as those $`f` holds.
:::

:::readable Koan.Func.WellFormed.decodeItem_eq (pin := Koan.Text.decodeFuncItem) (fingerprint := "18156704222277271366")
*Theorem: a function's item decodes back.* For every dialect with
signatures, validation rules and a lawful text, and every well-formed
function $`f`, an item as written that erases to the tree of $`f` decodes as
the item that is $`f`, at any positions. Such an item is a `func` whose
linkage and signature's attributes are those of the function and whose body is blocks,
so the decoder of items takes its branch for blocks: the only branch that
printed text reaches. The attributes of its results and its function decode
back by the theorems above, and its parameters' attributes, held in the
short form, and whether it ends in `...` read back as $`f` holds them.
:::

:::readable Koan.Extern.decodeItem_eq (pin := Koan.Text.decodeExternItem) (pin := Koan.Extern.tree) (fingerprint := "7460262627963045203")
*Theorem: an external declaration decodes back.* For every dialect with
signatures, validation rules and a lawful text, and every external
declaration $`e` whose header, the function with no blocks that it writes,
is well formed, an item as written that erases to the tree of $`e` decodes
as the item that is $`e`, at any positions. Its tree is that of the
function, of kind `extern`, so its body is no blocks, the attributes of its
results decode as the function's do, and its signature decodes as the
function's, by the theorems above; its parameters' attributes and whether
it ends in `...` read back as $`e` holds them. Its `nocallback` field is true
exactly when its tree carries that word.
:::
