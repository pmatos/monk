import VersoManual
import Koan.Syntax.Aggregate
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on aggregates' layouts, which renders
`Koan.Syntax.Aggregate` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Aggregates' layouts: readable blocks" =>

:::moduleDocs (fingerprint := "15797406244075812273")
:::

:::readable Koan.Field Koan.Aggregate Koan.Aggregate.types Koan.Aggregate.limit Koan.Aggregate.InLimits (fingerprint := "5887033974398046137")
*Definition: an aggregate's layout.* In M1 an aggregate is a layout over
memory, not a value (ADR-2026-11-09-1550). A layout is an item of the
core's kind `aggregate` (ADR-2026-11-16-1546): the memory it describes, by
its number, a size and an alignment, and a list of fields, all counted in
the units of that memory:

```grammar Koan.Field
\mathit{field}
offset,ty,count \{\mathsf{offset}~o,~\mathsf{ty}~t,~\mathsf{count}~c^?\,\}
```

```grammar Koan.Aggregate
\mathit{aggregate}
name,mem,size,align,fields \begin{array}{l} \{\mathsf{name}~s,~\mathsf{mem}~n, \\ \enspace \mathsf{size}~z,~\mathsf{align}~a, \\ \enspace \mathsf{fields}~\mathit{field}^*\,\} \end{array}
```

A field is one value of the scalar type $`t` at the offset $`o`, or, when it
has a count $`c`, a repeated field: an array of $`c` elements of $`t`. Each
element is rounded up to the alignment of $`t` (the human's ruling of
2026-11-16 on pmatos/funk#236), so four `i24` in memory 0 take 16 units, not 12. In
text a layout is written `aggregate @s() memory(n) size(z) align(a)`, then
`field(o, t)` or `field(o, t, c)` for each field, then `{` and `}` on the
next line. $`\mathrm{types}(A)` is the types it states, one for each field.
Every number of a layout is at most $`2^{64} - 1`, its limit; a layout
whose numbers are all within it is within its limits, and only such a
layout can be written.
:::

:::readable Koan.InitPiece.InLimits Koan.Global.InLimits (fingerprint := "12170612236632715491")
*Definition: a global within its limits.* The numbers of a
{ref "The-koan-specification--Abstract-syntax--Globals"}[global] are within
its limits when its memory, size and alignment, each count of zeros and
each offset of an address are at most $`2^{64} - 1`, an aggregate's limit.
A unit has no limit here: validation bounds it by its memory's unit width.
:::
