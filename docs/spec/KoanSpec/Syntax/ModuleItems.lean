import VersoManual
import Koan.Syntax.Module
import Koan.Validation.Rules
import Koan.Text.Lexical
import Koan.Text.Print
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Module items and declarations" =>

:::readable Koan.DialectItem Koan.DialectItem.types (pin := Koan.DialectItem.print) (fingerprint := "18310817214511520896")
*Definition: an item of a dialect's kind.* A dialect registers kinds of
item of its own, as it registers ops, so a new kind needs no new syntax
(ADR-2026-11-09-1543). An item of such a kind holds what the one
production of an item writes, with an empty body:

```grammar Koan.DialectItem
\mathit{ditem}
kind,name,params,results,attrs \begin{array}{l} \{\mathsf{kind}~k,~\mathsf{name}~s, \\ \enspace \mathsf{params}~(x : t)^*, \\ \enspace \mathsf{results}~t^*, \\ \enspace \mathsf{attrs}~\mathit{attr}^*\,\} \end{array}
```

$`k` is its kind, a word of a dialect such as `toy.cell`, and $`s` its
symbol, any string. Its attributes are the generic terms above, which the
dialect's rule for the kind reads, and say what a function's header cannot.
In text it is written `k @s(%x: t, …) -> t, … a … {`, then `}` on the next
line. $`\mathrm{types}(i)` is the types it states: its parameters' types,
then its results.
:::

:::readable Koan.acceptsCall Koan.acceptsCall_map (fingerprint := "18362184676079341512")
*Definition and theorem.* A fixed declaration accepts the exact list of operand types. A variadic declaration accepts a list starting with its fixed parameter types, including the prefix alone. The result list must always match exactly. Mapping the operand, parameter and result types through the same function preserves both equality and the prefix relation.
:::

:::readable Koan.Extern Koan.Extern.types (pin := Koan.Extern.print) (fingerprint := "9943634506270072364")
*Definition: an external declaration.* A module names a function that monk
did not compile by an external declaration (ADR-2026-11-09-1547): a symbol
and a signature, with no body. It holds the parameter and result types and their attributes.

```grammar Koan.Extern
\mathit{extern}
name,params,results,paramAttrs,resultAttrs,variadic,nocallback \begin{array}{l} \{\mathsf{name}~s, \\ \enspace \mathsf{params}~(x : t)^*, \\ \enspace \mathsf{results}~t^*, \\ \enspace \mathsf{paramAttrs}~(\mathit{attr}^*)^*, \\ \enspace \mathsf{resultAttrs}~(\mathit{attr}^*)^*, \\ \enspace \mathsf{variadic}~b, \\ \enspace \mathsf{nocallback}~c\,\} \end{array}
```

Its fields mean what a function's do: its parameters' attributes, such as
the core's markers `sext` and `zext`, are held the same way, and its
parameters may end in `...`, since code that monk did not compile may be
variadic. Its Boolean `nocallback` records the promise that the external code
cannot re-enter monk during this call. By default the promise is absent.
$`\mathrm{types}(e)` is the types it states: its
parameters' types, then its results.
:::

:::readable Koan.Item Koan.Item.name Koan.Item.func? Koan.Item.func?_func Koan.Item.func?_module Koan.Item.func?_dialect Koan.Item.func?_aggregate Koan.Item.func?_global Koan.Item.func?_extern Koan.Item.dialect? Koan.Item.aggregate? Koan.Item.global? Koan.Item.extern? (fingerprint := "5004715828385495902")
*Definition: an item.* An item is one entry of a module: a function, a
module nested in it (ADR-2026-11-10-1510), an item of a kind that a
dialect registers (ADR-2026-11-09-1543), an aggregate's layout
(ADR-2026-11-16-1546), a global (ADR-2026-11-09-1546), or an external
declaration (ADR-2026-11-09-1547):

```grammar Koan.Item
\mathit{item}
func \mathsf{func}~\mathit{func}
module \mathsf{module}~s~\mathit{name}^*~\mathit{item}^*~s^?
dialect \mathsf{dialect}~\mathit{ditem}
aggregate \mathsf{aggregate}~\mathit{aggregate}
global \mathsf{global}~\mathit{global}
extern \mathsf{extern}~\mathit{extern}
```

A module is a table of symbols, and koan lets such tables nest, as a device
module inside a host module does (ADR-2026-10-29-2016). A nested module
$`\mathsf{module}~s~x^*~i^*` has the symbol $`s`, its own dialect set
$`x^*` and its own items $`i^*`. Its optional target belongs to that nested
module. A module with no declaration has no target even inside a targeted module. Its set is its own, not its parent's, and
so are its symbols: an op refers by symbol only to an item of its own
table. In text it is written `module @s() { … }`, with its dialect set and
its items between the braces.

The symbol of an item, $`\mathrm{sym}(i)`, is the symbol of its function,
of its module, of its item of a dialect's kind, of its layout, of its
global or of its declaration. $`\mathrm{func?}(i)` is the function $`f` when $`i` is
$`\mathsf{func}~f`, and none otherwise; $`\mathrm{dialect?}(i)` is the
item $`d` when $`i` is $`\mathsf{dialect}~d`, $`\mathrm{aggregate?}(i)`
the layout $`A` when $`i` is $`\mathsf{aggregate}~A`, and
$`\mathrm{global?}(i)` the global $`G` when $`i` is $`\mathsf{global}~G`,
and $`\mathrm{extern?}(i)` the declaration $`e` when $`i` is
$`\mathsf{extern}~e`, each none otherwise.
:::

:::readable Koan.Module Koan.Module.funcs (pin := Koan.Module.Valid) (pin := Koan.Module.print) (pin := Koan.LocTable.print) (fingerprint := "7738538034072153996")
*Definition: a module.* A module is its dialect set, its
{ref "The-koan-specification--Abstract-syntax--Data-layouts"}[data layout],
its items, then its
{ref "The-koan-specification--Abstract-syntax--Locations"}[location table]:

```grammar Koan.Module
\mathit{module}
dialects,layout,items,locs,target \begin{array}{l} \{\mathsf{dialects}~\mathit{name}^*, \\ \enspace \mathsf{layout}~\mathit{entry}^*, \\ \enspace \mathsf{items}~\mathit{item}^*, \\ \enspace \mathsf{locs}~(r = \mathit{loc})^*, \\ \enspace \mathsf{target}~s^?\,\} \end{array}
```

The dialect set names the dialects other than the core whose words the
module writes; the core is in every module's set and is never named, and a
module whose set is empty uses the core alone. The data layout declares the
module's memories (ADR-2026-11-12-1821). It is the module's, at the top: a
nested module has none of its own, and the pointer types of its functions
name the memories of the module that holds it. A module whose layout is
empty has the default memory alone. In text, the dialect set comes first,
when it names a dialect, then the optional quoted target, the layout when it
declares a memory, then
the items, and the table, `locs { … }`, ends the module. One table serves
every item, however deeply it is nested.
$`\mathrm{funcs}(M)` is the sequence of the functions of the module $`M`,
in order: the $`\mathit{func}` of each item $`\mathsf{func}~\mathit{func}`.
The functions of a nested module are not among them: they are in its own
table.

A module is the unit that koan validates, runs and prints.
{ref "The-koan-specification--Validation--The-general-rules"}[Validation]
requires the location table to be well formed, each symbol table of the
module, its own and each nested module's, to be valid: each symbol names
one item of its table, and each function, and each item of a dialect's
kind, is valid in the context of its table; the layout to be valid and to
declare each memory that a type of the module names; each aggregate's
layout of each table to be valid in the layout; and each global of each
table to be valid in its own table.
:::
