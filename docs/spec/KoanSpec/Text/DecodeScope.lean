import VersoManual
import Koan.Text.DecodeScope
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the decoding step, which renders
`Koan.Text.DecodeScope` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "The decoding step: readable blocks" =>

:::moduleDocs (fingerprint := "10447521430761571432")
:::

:::readable Koan.Block.scopeDefs Koan.Operation.scopeDefs Koan.Region.scopeDefs (fingerprint := "4353577245299832916")
*Definitions: the definitions of blocks, ops and regions, in the order of
the first pass.* The
{ref "The-koan-specification--Text-format--Decoding"}[first pass] of
decoding reads definitions in the order of the text:

* for blocks, at any depth: the arguments of the first block, then the
  definitions of its ops, then those of the other blocks;
* for ops, at any depth: the results of the first op, then the definitions
  of the blocks of its regions, then those of the other ops;
* for regions: the definitions of the blocks of the first region, then
  those of the other regions.
:::

:::readable Koan.Block.scopeDefs_perm Koan.Operation.scopeDefs_perm Koan.Region.scopeDefs_perm Koan.Func.scopeDefs_perm (pin := Koan.Block.defs) (pin := Koan.Func.defs) (pin := Koan.Block.allBlocks) (pin := Koan.Operation.regionBlocks) (pin := Koan.Region.allBlocks) (fingerprint := "14202445607807429327")
*Theorems: the first pass reads the same definitions, in another order.*
For every dialect, each of these lists is a permutation of the other:

* the definitions of blocks in the order of the first pass, and the
  {ref "The-koan-specification--Validation--Scope-and-symbols"}[definitions]
  of each of those blocks and of the blocks of their ops' regions, at any
  depth, block by block;
* the definitions of ops in the order of the first pass, and the results
  of each op followed by the definitions of each block of their regions,
  at any depth;
* the definitions of regions in the order of the first pass, and the
  definitions of each of their blocks, at any depth;
* for a function $`f`, its parameters followed by the definitions of its
  blocks in the order of the first pass, and $`\mathrm{defs}(f)`, every
  value $`f` defines.

A block's definitions list its arguments and all its ops' results before
the blocks of their regions, and the first pass does not, so the lists
differ only in order. Validation and well-formedness speak of
$`\mathrm{defs}(f)`, so the order must be set aside.
:::

:::readable Koan.find?_fst_eq_some (fingerprint := "16708056409914161712")
*Theorem: with distinct names, a value has the type of its one
definition.* For every dialect and every list $`L` of values with their
types whose names are distinct, the first entry of $`L` for the name $`x`
has the type $`t` exactly when $`(x, t)` is in $`L`. It lets the proofs
replace the
{ref "The-koan-specification--Validation--Scope-and-symbols"}[type of a value in a function],
found by its first definition, by membership in the function's
definitions.
:::

:::readable Koan.Text.Scope.Holds (pin := Koan.Text.Scope) (fingerprint := "7561512466526387255")
*Definition: a scope that holds a list.* A
{ref "The-koan-specification--Text-format--Decoding"}[scope] $`\mathit{sc}`,
a table from names to types, _holds_ a list $`L` of values with their types
when it gives a value $`x` the type $`t` exactly when $`(x, t)` is in $`L`:

$$`\begin{aligned} & \mathrm{holds}(\mathit{sc}, L) \iff \\ & \quad \forall\, x, t.\ \bigl(\mathit{sc}(x) = t \iff (x, t) \in L\bigr) \end{aligned}`

So it gives each value of $`L` its type, and no other value a type.
:::

:::readable Koan.Text.Scope.holds_empty Koan.Text.Scope.Holds.contains_eq_false Koan.Text.Scope.Holds.insert (fingerprint := "3147649688151122533")
*Theorems: the empty scope, and adding a value.* For every dialect:

* the empty scope holds the empty list;
* a scope that holds $`L` does not contain a name that $`L` does not name;
* if a scope holds $`L`, and $`L` does not name $`x`, then the scope with
  $`x` added with the type $`t` holds $`L` followed by $`(x, t)`.

The first pass starts from the empty scope and adds one value at a time.
:::

:::readable Koan.Text.nodup_fst_left (fingerprint := "7219988631545067672")
*Lemma: proof plumbing.* If the names of $`L` followed by $`M` are
distinct, so are the names of $`L`.
:::

:::readable Koan.Text.decodeDef_eq Koan.Text.mapM_decodeDef (pin := Koan.Text.decodeDef) (pin := Koan.Text.decodeType) (fingerprint := "5375267256845618986")
*Theorems: definitions decode back.* For every dialect with a
{ref "The-koan-specification--Text-format--Grammar"}[text format]:

* a definition as written that
  {ref "The-koan-specification--Text-format--The-tree-that-the-grammar-reads"}[erases]
  to the tree of $`x : T` decodes as $`x : T`, when
  $`\mathrm{decodety}(\mathrm{tyattr}(T)) = T`;
* definitions as written that erase to the trees of $`x_1 : T_1, \dots,
  x_n : T_n` decode, one after the other, as those definitions, when
  $`\mathrm{decodety}(\mathrm{tyattr}(T_i)) = T_i` for each $`i`.

Here $`\mathrm{decodety}` is the dialect's reader of types. The position of
a definition matters only to an error, and there is none.
:::

:::readable Koan.Text.Defines (pin := Koan.Text.Scope) (fingerprint := "7071049554814953392")
*Definition: a pass adds definitions.* Let $`\mathit{define}` be a pass,
which adds to a scope what it reads from some part of a tree, or fails,
and let $`\tau` be a part without positions and $`y^*` a list of
values with their types. The pass _adds_ $`y^*` for $`\tau`
when, for every part $`a` that erases to $`\tau` and every scope
$`\mathit{sc}` that holds a list $`L`, if the names of $`L` followed by
$`y^*` are distinct, then the pass on $`\mathit{sc}` and $`a` succeeds with
a scope that holds $`L` followed by $`y^*`.

The condition on names is what keeps the pass from finding a value twice;
a well-formed function meets it.
:::

:::readable Koan.Text.define_defines (pin := Koan.Text.define) (fingerprint := "9435076802513458673")
*Theorem: adding definitions as written adds them.* For every dialect with a text
format and every list of definitions $`y_1 : T_1, \dots, y_n : T_n` such
that $`\mathrm{decodety}(\mathrm{tyattr}(T_i)) = T_i` for each $`i`, the
reader that adds definitions to a scope adds $`y_1 : T_1, \dots, y_n : T_n`
for their trees, in order.
:::

:::readable Koan.Text.defineBlocks_nil Koan.Text.defineBlocks_cons Koan.Text.defineOps_nil Koan.Text.defineOps_cons Koan.Text.defineRegions_nil Koan.Text.defineRegions_cons (pin := Koan.Text.defineBlocks) (pin := Koan.Text.defineOps) (pin := Koan.Text.defineRegions) (fingerprint := "17348847749547624731")
*Theorems: the first pass adds definitions, one element at a time.* For
every dialect with a text format, the first pass on blocks, on ops and on
regions adds, for their trees, their definitions in the order of the first
pass:

* for no blocks, no ops or no regions: it adds nothing;
* for a block followed by blocks $`b^*`: it adds them when the types of the
  block's arguments decode back to themselves, the pass on ops adds those
  of the block's ops, and the pass on blocks adds those of $`b^*`;
* for an op followed by ops $`o^*`: it adds them when the types of the op's
  results decode back to themselves, the pass on regions adds those of the
  op's regions, and the pass on ops adds those of $`o^*`;
* for a region of any kind followed by regions $`r^*`: it adds them when
  the pass on blocks adds those of the region's blocks, and the pass on
  regions adds those of $`r^*`.

Here a type $`T` _decodes back to itself_ when
$`\mathrm{decodety}(\mathrm{tyattr}(T)) = T`.
:::

:::readable Koan.Block.defines Koan.Operation.defines Koan.Region.defines (fingerprint := "13738715201779936765")
*Theorems: the first pass adds every definition, at any depth.* For every
dialect with a text format, the first pass on blocks adds, for their trees,
their definitions in the order of the first pass, when the type of each of
those definitions decodes back to itself; and so do the first pass on ops
and the first pass on regions. The three are proved together, by recursion
on the blocks, ops and regions, from the lemmas above.
:::

:::readable Koan.Func.WellFormed.decodeTy_def (pin := Koan.Func.WellFormed) (pin := Koan.Func.defs) (pin := Koan.Func.types) (fingerprint := "13073628002923994292")
*Theorem: every type that a well-formed function defines decodes back.* For
every dialect with signatures and a text format, every
{ref "The-koan-specification--Text-format--Round-trips"}[well-formed]
function $`f`, and every value $`y : T` of $`\mathrm{defs}(f)`, that is,
every value that $`f` defines at any depth with its type:
$`\mathrm{decodety}(\mathrm{tyattr}(T)) = T`.
:::

:::readable Koan.Func.WellFormed.scope (pin := Koan.Func.typeOf) (pin := Koan.Func.WellFormed) (pin := Koan.Text.define) (pin := Koan.Text.defineBlocks) (fingerprint := "946688950225773142")
*Theorem: the first pass on a well-formed function gives each value its
type.* For every dialect with
signatures and a text format, every well-formed function $`f`, parameters
as written that erase to the trees of the parameters of $`f`, and blocks as
written that erase to the trees of the blocks of $`f`: adding the
parameters to the empty scope succeeds with a scope $`\mathit{sc}_1`,
adding the definitions of the blocks to $`\mathit{sc}_1` succeeds with a
scope $`\mathit{sc}`, and $`\mathit{sc}` gives each name $`x` the type
$`\mathrm{type}_f(x)`, and no type when $`f` does not define $`x`.

Here $`\mathrm{type}_f(x)` is the type of the
{ref "The-koan-specification--Validation--Scope-and-symbols"}[first definition]
of $`x` in $`f`. A well-formed function names each value once, so the
pass finds no value twice, and the order of the first pass does not
matter.
:::
