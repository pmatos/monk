import VersoManual
import Koan.Text.ReadTree
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "The grammar’s syntax tree" =>

:::moduleDocs (fingerprint := "8701612370318359586")
:::

:::readable Koan.Text.SDef (fingerprint := "202918211206796591")
*Definition: a definition as written.* A definition `%x: T` is read as the
record:

```grammar Koan.Text.SDef
\mathit{sdef}
name,pos,ty,tyPos \begin{array}{l} \{\mathsf{name}~x,~\mathsf{pos}~p, \\ \enspace \mathsf{ty}~a,~\mathsf{ty\_pos}~q\,\} \end{array}
```

As in the
{ref "The-koan-specification--Abstract-syntax--Modules___-functions___-blocks-and-ops"}[abstract syntax],
$`\{\mathsf{f}_1~A_1, \dots\}` is a record, with a field $`\mathsf{f}_i`
that holds an $`A_i` for each $`i`. Here $`x` is the value's name and $`p` its
{ref "The-koan-specification--Text-format--Round-trips"}[position],
$`a` the type as written, an
{ref "The-koan-specification--Text-format--Grammar"}[attribute], and $`q`
the type's position ($`\mathsf{ty\_pos}` is `tyPos` in the Lean). Decoding
rejects a type, or a value defined twice, at these positions.
:::

:::readable Koan.Text.SOp Koan.Text.SBlock Koan.Text.SRegion (fingerprint := "12778635343922800209")
*Definition: ops, blocks and regions as written.* An op, a block and a
region are read as these records, before any op is decoded:

```grammar Koan.Text.SOp
\mathit{sop}
results,name,namePos,attrs,operands,succs,regions,loc \begin{array}{l} \{\mathsf{results}~\mathit{sdef}^*, \\ \enspace \mathsf{name}~n,~\mathsf{name\_pos}~p, \\ \enspace \mathsf{attrs}~a^*, \\ \enspace \mathsf{operands}~(x, q)^*, \\ \enspace \mathsf{succs}~\mathit{succ}^*, \\ \enspace \mathsf{regions}~\mathit{sregion}^*, \\ \enspace \mathsf{loc}~r\,\} \end{array}
```

```grammar Koan.Text.SBlock
\mathit{sblock}
label,params,ops \begin{array}{l} \{\mathsf{label}~\ell, \\ \enspace \mathsf{params}~\mathit{sdef}^*, \\ \enspace \mathsf{ops}~\mathit{sop}^*\,\} \end{array}
```

```grammar Koan.Text.SRegion
\mathit{sregion}
kind,blocks \{\mathsf{kind}~k^?,~\mathsf{blocks}~\mathit{sblock}^*\}
```

An op keeps its results as written, its name $`n` with its position $`p`
($`\mathsf{name\_pos}` is `namePos` in the Lean), its attributes, each operand
$`x` with its position $`q`, its
{ref "The-koan-specification--Abstract-syntax--Modules___-functions___-blocks-and-ops"}[successors],
its regions and its location reference $`r`. A block keeps its label, its
arguments as written and its ops; a region, the kind it names, if any, and
its blocks. Nothing here
depends on the dialect: the name and attributes of an op stay as written
until decoding.
:::

:::readable Koan.Text.SItem Koan.Text.SBody (fingerprint := "309002983872039146")
*Definition: an item, and its body, as written.* An item is read as the
record below. A body holds either blocks or an item list with its dialect
set and optional module target.

```grammar Koan.Text.SItem
\mathit{sitem}
kind,kindPos,name,params,paramAttrs,variadic,results,resultAttrs,attrs,body,modifier \begin{array}{l} \{\mathsf{kind}~k, \\ \enspace \mathsf{kind\_pos}~p, \\ \enspace \mathsf{name}~s, \\ \enspace \mathsf{params}~\mathit{sdef}^*, \\ \enspace \mathsf{param\_attrs}~((a, q)^*)^*, \\ \enspace \mathsf{variadic}~q^?, \\ \enspace \mathsf{results}~(a, q)^*, \\ \enspace \mathsf{result\_attrs}~((a, q)^*)^*, \\ \enspace \mathsf{attrs}~(a, q)^*, \\ \enspace \mathsf{body}~\mathit{sbody}, \\ \enspace \mathsf{modifier}~w^?\,\} \end{array}
```

```grammar Koan.Text.SBody
\mathit{sbody}
blocks \mathsf{blocks}~\mathit{sblock}^*
items  \mathsf{items}~\mathit{name}^*~\mathit{sitem}^*~s^?
```

An item keeps its kind $`k`, a word, with its position $`p`
($`\mathsf{kind\_pos}` is `kindPos` in the Lean), its symbol $`s`, its
parameters, the attributes after each parameter's type, the position of
the `...` that ends its parameters, if they end in it, each result type,
the attributes after each result's type but the last's, and its
attributes, each attribute $`a` with its position $`q`
($`\mathsf{param\_attrs}` and $`\mathsf{result\_attrs}` are
`paramAttrs` and `resultAttrs` in the Lean). The attributes after the last
result's type start its attributes: the grammar cannot tell them apart,
and decoding assigns them. An item body holds blocks or a dialect set, its items and
its optional target. An empty body holds no blocks. The optional word before the symbol records
`export` on a function or `nocallback` on an external declaration. A `func` with blocks and a `module` with
a dialect set, a target or items decode; the tree reads other kinds so that a later
kind needs no change to this step.
:::

:::readable Koan.Text.SModule (fingerprint := "3191694398994804593")
*Definition: a module as written.* A module is read as its dialect set,
the names it writes after the word `dialects`, then the entries of its data
layout, each attribute it writes after the word `layout` with its position,
then its items, then its
{ref "The-koan-specification--Abstract-syntax--Locations"}[location table],
which has a fixed syntax and is read in full:

```grammar Koan.Text.SModule
\mathit{smodule}
dialects,layout,items,locs,target \begin{array}{l} \{\mathsf{dialects}~\mathit{name}^*, \\ \enspace \mathsf{layout}~(a, p)^*, \\ \enspace \mathsf{items}~\mathit{sitem}^*, \\ \enspace \mathsf{locs}~\mathit{table}, \\ \enspace \mathsf{target}~s^?\,\} \end{array}
```
The optional target comes from a quoted string after the dialect set. Each
nested item body records its own target independently.
:::
