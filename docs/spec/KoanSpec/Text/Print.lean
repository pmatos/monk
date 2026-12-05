import VersoManual
import Koan.Text.Print
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the canonical printer, which renders
`Koan.Text.Print` (ADR-2026-11-05-2012). Each block explains declarations of
that module and pins their fingerprint; the build fails when the Lean
changes under it.
-/

#doc (Manual) "The canonical printer: readable blocks" =>

:::moduleDocs (fingerprint := "59696465033173213")
:::

:::readable Koan.Attr.print (pin := Koan.Text.quote) (pin := Koan.Text.printInt) (pin := Koan.Text.printSymbol) (fingerprint := "3349243247223217044")
*Definition: an attribute in text.* The text of an
{ref "The-koan-specification--Text-format--Grammar"}[attribute] $`a`,
$`\mathrm{print}(a)`, is:

$$`\begin{aligned} \mathrm{print}(\mathsf{word}~w) &= w \\ \mathrm{print}(\mathsf{int}~i) &= \mathrm{printint}(i) \\ \mathrm{print}(\mathsf{str}~s) &= \mathrm{quote}(s) \\ \mathrm{print}(\mathsf{sym}~s) &= \mathrm{printsym}(s) \\ \mathrm{print}(\mathsf{app}~h~a_1 \dots a_n) &= h\,\texttt{(}\,\mathrm{print}(a_1)\texttt{,} \\ &\quad \dots\texttt{,}~\mathrm{print}(a_n)\,\texttt{)} \\ \mathrm{print}(\mathsf{float}~l) &= l \end{aligned}`

where $`\mathrm{printint}(i)`, $`\mathrm{quote}(s)` and $`\mathrm{printsym}(s)` are
the one spelling of an integer, a string and a symbol, from the
{ref "The-koan-specification--Text-format--Tokens"}[tokens section], and a
float literal $`l` is written as that section writes it, such as `-1.5e-7`
or `0x7fc00000`. The
arguments of an applied attribute are separated by a comma and a space, and
`h()` is printed for $`n = 0`. A type is printed the same way, as the
attribute that its dialect writes it as.
:::

:::readable Koan.printLocRef Koan.Location.print (pin := Koan.Location) (pin := Koan.Text.quote) (fingerprint := "10663291845250931948")
*Definition: a location reference and a location in text.* The
{ref "The-koan-specification--Abstract-syntax--Locations"}[location reference]
$`r` is written `@` followed by $`r` in decimal. Each location is written
as the location table shows it, with each string quoted and each reference
written as above:

* $`\mathsf{unknown}` is `unknown`;
* $`\mathsf{range}~\mathit{file}~l_1~c_1~l_2~c_2` is
  `"file":l₁:c₁ to l₂:c₂`, with no spaces around the colons;
* $`\mathsf{name}~n` is `name("n")`;
* $`\mathsf{callsite}~r_1~r_2` is `callsite(@r₁ at @r₂)`;
* $`\mathsf{fused}~r_1 \dots r_n` is `fused(@r₁, …, @rₙ)`, and `fused()`
  when $`n = 0`;
* $`\mathsf{derived}~r` is `derived(@r)`.
:::

:::readable Koan.indent Koan.printDef Koan.printDefs Koan.Succ.print (pin := Koan.Succ) (fingerprint := "543405787228124782")
*Definition: indentation, definitions and successors in text.*
$`\mathrm{indent}(n)` is $`n` spaces. A definition of the value $`x` with
the type $`t` is written `%x: T`, where `T` is the attribute that the
{ref "The-koan-specification--Text-format--Grammar"}[dialect writes]
$`t` as, printed. A list of definitions is written with a comma and a space
between each two. A
{ref "The-koan-specification--Abstract-syntax--Modules___-functions___-blocks-and-ops"}[successor]
to the block $`\ell` that passes $`x_1, \dots, x_n` is written
`^ℓ(%x₁, …, %xₙ)`, and `^ℓ` when $`n = 0`.
:::

:::readable Koan.printKind Koan.Operation.print Koan.Region.printList Koan.Block.printList Koan.Operation.printList (pin := Koan.Operation) (pin := Koan.Block) (fingerprint := "10641112812148629080")
*Definition: an op, with its regions and their blocks, in text.* An op at
the indentation $`n` is one line, made of, in order:

* $`\mathrm{indent}(n)`;
* when the op has results, their definitions, then ` = `;
* the op's name, then each of its attributes, each after one space;
* when the op has operands or successors, one space, then the operands as
  `%x`, then the successors, all separated by a comma and a space;
* for each region of the op, ` {`, then one space and the region's kind
  when it names one, a line feed, the region's blocks at the indentation
  $`n + 2`, then $`\mathrm{indent}(n)` and `}`;
* one space, the op's location reference, and a line feed.

A block with the label $`\ell` at the indentation $`n` is a line of
$`\mathrm{indent}(n)` and `^ℓ:`, or `^ℓ(%x: T, …):` with the definitions
of its arguments when it has any, followed by its ops at the indentation
$`n + 2`. A list of blocks, or of ops, is each of them in turn.
So `%s: i32 = add nsw %a, %b @3` is an op at the indentation 2 with one
result, one attribute, two operands and the location reference 3.
:::

:::readable Koan.DialectItem.print (pin := Koan.DialectItem) (fingerprint := "10954223134131350573")
*Definition: an item of a dialect's kind, in text.* An item of a dialect's
kind at the indentation $`n`, with the kind $`k`, the symbol $`s`, the
parameters $`p^*`, the result types $`t_1, \dots, t_m` and the attributes
$`a_1, \dots, a_j`, is written as a function's header with $`k` in place
of `func`, then its attributes, then its empty body:

* $`n` spaces, $`k`, a space, $`\mathrm{printsym}(s)`, then its
  parameters' definitions in parentheses;
* when $`m > 0`, ` -> ` and the result types, separated by a comma and a
  space;
* a space before each attribute $`a_i`, written as an attribute;
* ` {`, a line feed, $`n` spaces, `}` and a line feed.

So `toy.cell @c() -> toy.flag 1 {`, then `}` on the next line, is an item
of the kind `toy.cell` (ADR-2026-11-09-1543).
:::

:::readable Koan.printAttrs Koan.Func.printParams Koan.Func.printResults (pin := Koan.Func.paramAttrsAll) (pin := Koan.Func.resultAttrsAll) (fingerprint := "3296235801633580341")
*Definition: a function's signature in text.* Attributes are written each
after a space. A function's parameters are written each as its definition
followed by its attributes, separated by a comma and a space, then `...`
when the function is variadic, after `, ` when a parameter comes before:
`%c: i8 sext, %n: i32, ...`. Its results are written as nothing when it
returns nothing, and otherwise as ` -> ` and each result type followed by
its attributes, separated by a comma and a space: ` -> i8 zext, i32`.
:::

:::readable Koan.Func.printHead Koan.Func.print Koan.printDialects Koan.printTarget Koan.Extern.print Koan.Item.print Koan.Item.printList (pin := Koan.Text.printSymbol) (fingerprint := "6284109180646797495")
*Definition: a function, a dialect set, and items, in text.* A function at
the indentation $`n`, with the symbol $`s` and the body $`b^*`, is written:

* $`n` spaces, `func`, a space, `export ` when the function is exported,
  $`\mathrm{printsym}(s)`, then its
  parameters in parentheses, with no space before them:
  `func @sum(%n: i32)` or `func export @sum(%n: i32)`;
* its results;
* ` {`, a line feed, its blocks at the indentation $`n`, then $`n` spaces,
  `}` and a line feed.

A `func` writes the attributes of its parameters and results with them,
and no attributes of its own. A dialect set
$`x_1, \dots, x_k` at the indentation $`n` is written as $`n` spaces,
`dialects x₁, …, xₖ`, a line feed and an empty line, and as nothing when
$`k = 0`.

An item that is a function is written as that function, an item of a
dialect's kind as that item, and an aggregate's layout as the item of kind
`aggregate` that writes it, with no parameters or results and its
attributes, and a global as the item of kind `global` that writes it, in the
same way. An external declaration at the indentation $`n` is written as a
function's header is, with `extern` in place of `func`: $`n` spaces,
`extern`, a space, the word `nocallback` and a space when marked, its symbol, its parameters and its results, then ` {`, a
line feed, $`n` spaces, `}` and a line feed, as
`extern @printf(%fmt: ptr, ...) -> i32 {` and `}`. A marked declaration starts with `extern nocallback @g()` and has the same empty body. A nested module
with the symbol $`s`, the dialect set $`x^*` and the items $`i^*`, at the
indentation $`n`, is written as $`n` spaces, `module `,
$`\mathrm{printsym}(s)`, `() {` and a line feed; then its dialect set, its
declared target and its items at the indentation $`n + 2`; then $`n` spaces, `}` and a line
feed (ADR-2026-11-10-1510). Items at the indentation $`n` are each written,
followed by an empty line.
A declared target prints on its own line, using the string literal escapes.
A blank line separates it from the layout or the first item.
:::

:::readable Koan.printLayout (pin := Koan.MemLayout.attr) (fingerprint := "13054108051526688285")
*Definition: a data layout in text.* The empty layout is written as
nothing. Any other is the word `layout`, a space, what each entry writes,
separated by `, `, then a line feed and an empty line. So
`layout memory(1, unit(16), pointer(32), little)` and an empty line declare
memory 1.
:::

:::readable Koan.LocTable.print Koan.Module.print (fingerprint := "9550326205041226843")
*Definition: the location table, and a module, in text.* The
{ref "The-koan-specification--Abstract-syntax--Locations"}[location table]
is written `locs {` and a line feed, then each entry $`r = \mathit{loc}`
in the order the table stores them, as the line `  @r = loc`, indented by
two spaces, then `}` and a line feed. A module is its dialect set, then its
declared target, then its data layout, then its items, each followed by an
empty line, all at the indentation 0, and then its location table. So every
text ends with a line feed, and a module with no dialects, no target, the
empty layout and no items is
`locs {` and `}` on two lines. The
{ref "The-koan-specification--Text-format--Example"}[example] shows a
module in this layout.
:::
