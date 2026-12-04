import VersoManual
import Koan.Text.Tree
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the tree that the grammar reads,
which renders `Koan.Text.Tree` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "The tree that the grammar reads: readable blocks" =>

:::moduleDocs (fingerprint := "18079517914428723895")
:::

:::readable Koan.TextPos.zero (pin := Koan.TextPos) (fingerprint := "5748794578666475686")
*Definition: the empty position.* $`p_0` is the
{ref "The-koan-specification--Text-format--Round-trips"}[position] at line 0,
column 0. No token of a text stands there, since lines and columns count
from 1. A module has no text, so its tree puts $`p_0` at every position.
:::

:::readable Koan.Text.SDef.erase Koan.Text.eraseAt (pin := Koan.Text.SDef) (fingerprint := "7005553292841258072")
*Definitions: a definition, and a part with its position, without
positions.* A
{ref "The-koan-specification--Text-format--Reading-the-grammar"}[definition as written]
keeps its value's name and its type, and both its positions become $`p_0`:

$$`\begin{aligned} & \mathrm{erase}(\{\mathsf{name}~x,~\mathsf{pos}~p,~\mathsf{ty}~a,~\mathsf{ty\_pos}~q\}) \\ & \quad = \{\mathsf{name}~x,~\mathsf{pos}~p_0,~\mathsf{ty}~a,~\mathsf{ty\_pos}~p_0\} \end{aligned}`

A part $`v` written at a position $`p`, such as an operand or a result
type, keeps $`v` and moves to $`p_0`: $`\mathrm{erase}(v, p) = (v, p_0)`.
:::

:::readable Koan.Text.SOp.erase Koan.Text.SRegion.eraseList Koan.Text.SBlock.eraseList Koan.Text.SOp.eraseList (pin := Koan.Text.SOp) (pin := Koan.Text.SBlock) (pin := Koan.Text.SRegion) (fingerprint := "12994087591072659857")
*Definitions: ops, regions and blocks without positions, at any depth.*
$`\mathrm{erase}` of an
{ref "The-koan-specification--Text-format--Reading-the-grammar"}[op as written]
erases its results and puts its name at $`p_0` and each operand at
$`p_0`. It keeps the op's name, attributes, successors and location
reference, and erases its regions. Erasing a region keeps its kind and
erases its blocks, and
erasing a block keeps its label and erases its arguments and its ops. A
list is erased element by element. The four definitions call one another,
as an op may hold regions.
:::

:::readable Koan.Text.SItem.erase Koan.Text.SBody.erase Koan.Text.SItem.eraseList (pin := Koan.Text.SItem) (pin := Koan.Text.SBody) (fingerprint := "17125350015067993070")
*Definitions: items and their bodies without positions, at any depth.*
$`\mathrm{erase}` of an
{ref "The-koan-specification--Text-format--Reading-the-grammar"}[item as written]
keeps its kind and its symbol, puts its kind at $`p_0`, erases its
parameters, puts each result type and each attribute, its own or a
parameter's or a result's, at $`p_0`, and the `...` that ends its
parameters, if any, at $`p_0` too. A body
of blocks erases its blocks, and a body of items keeps its dialect set and
its optional target and erases its items.
:::

:::readable Koan.Text.SModule.erase (pin := Koan.Text.SModule) (fingerprint := "8331410590156832486")
*Definition: a module as written, without positions.* $`\mathrm{erase}` of
a module as written erases the position of each entry of its data layout,
erases each of its items, and keeps its dialect set, its location table
and its optional target, which hold no position.

A tree $`s` _erases to_ a tree $`t` when $`\mathrm{erase}(s) = t`: the
two differ at most in their positions.
:::

:::readable Koan.Text.SOp.eraseList_eq_map Koan.Text.SItem.eraseList_eq_map (fingerprint := "11055079339156385838")
*Lemmas: proof plumbing.* Erasing a list of ops, or of items, element by
element is mapping $`\mathrm{erase}` over it. The proofs rewrite with them.
:::

:::readable Koan.defTree (pin := Koan.DialectText) (fingerprint := "17930568263960237694")
*Definition: the tree of a definition.* For every dialect with a
{ref "The-koan-specification--Text-format--Grammar"}[text format], which
writes each type $`T` as the attribute $`\mathrm{tyattr}(T)`, the tree of a
definition $`x : T` is

$$`\begin{aligned} & \mathrm{tree}(x : T) = \{\mathsf{name}~x,~\mathsf{pos}~p_0, \\ & \quad \mathsf{ty}~\mathrm{tyattr}(T),~\mathsf{ty\_pos}~p_0\} \end{aligned}`
:::

:::readable Koan.Operation.tree Koan.Region.treeList Koan.Block.treeList Koan.Operation.treeList (pin := Koan.Operation) (pin := Koan.Block) (pin := Koan.Region) (pin := Koan.DialectText) (fingerprint := "17346422653786979498")
*Definitions: the trees of ops, regions and blocks.* The tree of an
{ref "The-koan-specification--Abstract-syntax--Modules___-functions___-blocks-and-ops"}[op]
with the op instance $`\iota` holds:

* the trees of its results;
* its name $`\mathrm{opname}(\iota)` and its attributes
  $`\mathrm{opattrs}(\iota)`, as the dialect writes them, with the name at
  $`p_0`;
* each operand at $`p_0`;
* its successors, the trees of its regions, and its location reference.

The tree of a region is its kind and the trees of its blocks, and the tree
of a block
holds its label, the trees of its arguments and the trees of its ops. The
tree of a list is the tree of each element.
:::

:::readable Koan.attrsTree (fingerprint := "18001909902187985021")
*Definition: the tree of attributes.* The tree of a list of attributes puts
each at $`p_0`.
:::

:::readable Koan.Func.tree Koan.moduleBody Koan.DialectItem.tree Koan.Extern.tree Koan.Item.tree Koan.Item.treeList Koan.Item.treeList_eq_map (pin := Koan.Func) (pin := Koan.Item) (pin := Koan.DialectText) (fingerprint := "2284891817080692502")
*Definitions: the tree of a function, and of an item.* The tree of a
function $`f` is the item of kind `func`, at $`p_0`, with:

* the linkage and symbol of $`f`, the trees of its parameters, the tree of the
  attributes of each parameter, and a `...` at $`p_0` when $`f` is
  variadic;
* each result type $`t` as $`\mathrm{tyattr}(t)` at $`p_0`, and the tree
  of the attributes of each result but the last;
* the tree of the attributes of its last result as its attributes, or none
  when it has no results: the grammar reads them as the item's;
* as its body, the trees of the blocks of $`f`: a body of blocks, even
  when $`f` has none.

The tree of an item $`i` of a dialect's kind is the item of the kind of
$`i`, at $`p_0`, with the symbol of $`i`, the trees of its parameters, each
with no attributes, no `...`, each result type $`t` as
$`\mathrm{tyattr}(t)` at $`p_0`, each but the last with no attributes,
each attribute of $`i` at $`p_0`, and an empty body of blocks.

The tree of an item that is a function is the tree of its function, the
tree of an item of a dialect's kind is the tree of that item, and the tree
of an aggregate's layout is the tree of the item that writes it: of kind
`aggregate`, with its symbol, no parameters or results, its attributes and
an empty body; the tree of a global is likewise the tree of the item of
kind `global` that writes it. The tree of an external declaration is the
tree of the function whose header it writes, with no blocks, of kind
`extern`, with the modifier `nocallback` exactly when marked. Its body
is no blocks. The
tree of a nested module with the symbol $`s`, the dialect set $`x^*` and
the items $`i^*` is the item of kind `module`, at $`p_0`, with the symbol
$`s`, no parameters, results or attributes, and as its body the dialect set
$`x^*`, the trees of $`i^*` and its optional target; but when $`x^*` and
$`i^*` are both empty and it declares no target, its body is no blocks, as
the grammar reads an empty body. The trees of a
list of items are the tree of each, in order.
:::

:::readable Koan.Module.tree (pin := Koan.Module) (fingerprint := "16824099160238017788")
*Definition: the tree of a module.* The tree of a module $`m`,
$`\mathrm{tree}(m)`, holds its dialect set, what each entry of its data
layout writes, at the zero position, the trees of its items, in order, and
its location table.

It is what the grammar would read from the text of $`m` if the text had
no positions. The
{ref "The-koan-specification--Text-format--The-module-read-back"}[grammar step]
shows that reading the printed text gives a tree that erases to
$`\mathrm{tree}(m)`, and the
{ref "The-koan-specification--Text-format--The-module-decoded-back"}[decoding step]
that decoding such a tree gives $`m` back.
:::

:::readable Koan.Operation.treeList_eq_map (fingerprint := "13173654848286672080")
*Lemma: proof plumbing.* The trees of a list of ops are the tree of each
op, mapped over the list.
:::

:::readable Koan.SDef.erase_eq_defTree (fingerprint := "10058070527987884479")
*Theorem: a definition erases to the tree of $`x : T` exactly when it
names $`x` and writes $`T`.* For every
dialect with a text format, a definition as written erases to the tree of
the definition $`x : T` exactly when its value's name is $`x` and its type
as written is $`\mathrm{tyattr}(T)`.
:::

:::readable Koan.SOp.erase_eq_tree (fingerprint := "1965673311421805861")
*Theorem: what an op that erases to an op's tree holds.* For every dialect
with a text format, if an op as written $`s` erases to the tree of an op
$`o` with the op instance $`\iota`, then:

* the results of $`s` erase to the trees of the results of $`o`;
* the name of $`s` is $`\mathrm{opname}(\iota)`, and its attributes are
  $`\mathrm{opattrs}(\iota)`;
* the names of the operands of $`s`, without their positions, are the
  operands of $`o`;
* the successors of $`s` are those of $`o`;
* the regions of $`s` erase to the trees of the regions of $`o`;
* the location reference of $`s` is that of $`o`.

The decoding step reads each part of the op off these equations.
:::

:::readable Koan.SOp.eraseList_eq_nil Koan.SOp.eraseList_eq_cons Koan.SBlock.eraseList_eq_nil Koan.SBlock.eraseList_eq_cons Koan.SRegion.eraseList_eq_nil Koan.SRegion.eraseList_eq_cons (fingerprint := "9454992972090579092")
*Theorems: lists that erase to the trees of lists.* For every dialect with
a text format:

* the only list of ops as written that erases to the trees of no ops is
  the empty list, and the same holds for blocks and for regions;
* a list of ops as written that erases to the trees of $`o` followed by
  $`o^*` is an op that erases to the tree of $`o`, followed by ops that
  erase to the trees of $`o^*`;
* a list of blocks as written that erases to the trees of a block $`b`
  followed by $`b^*` is a block with the label of $`b`, whose arguments
  and ops erase to the trees of those of $`b`, followed by blocks that
  erase to the trees of $`b^*`;
* a list of regions as written that erases to the trees of a region $`r`
  followed by $`r^*` is a region of the kind of $`r` whose blocks erase to
  the trees of the blocks of $`r`, followed by regions that erase to the
  trees of $`r^*`.

The decoding step goes down a tree with them, one element at a time.
:::

:::readable Koan.SItem.erase_eq_funcTree (fingerprint := "5470498916328526869")
*Theorem: what an item that erases to a function's tree holds.* For every
dialect with a text format, if an item as written $`s` erases to the tree
of a function $`f`, then:

* the kind of $`s` is `func`, its symbol is that of $`f`, and its modifier
  is the word `export` when $`f` is exported and none otherwise;
* its parameters erase to the trees of the parameters of $`f`, and their
  attributes, without positions, are those of each parameter of $`f`;
* its parameters end in `...` exactly when $`f` is variadic;
* its result types, without their positions, are $`\mathrm{tyattr}(t)`
  for each result type $`t` of $`f`, and the attributes of each result but
  the last are those of each result of $`f` but the last;
* its attributes are those of the last result of $`f`, or none when $`f`
  has no results;
* its body is a body of blocks, which erase to the trees of the blocks of
  $`f`.
:::

:::readable Koan.SModule.erase_eq_tree (fingerprint := "7356140491020376076")
*Theorem: what a module that erases to a module's tree holds.* For every
dialect with a text format, if a module as written $`s` erases to the tree
of a module $`m`, then the dialect set of $`s` is that of $`m`, the entries
of the layout of $`s` are, positions aside, what the entries of the layout
of $`m` write, the items of $`s` erase to the trees of the items of $`m`,
and the location table and the target of $`s` are those of $`m`.
:::
