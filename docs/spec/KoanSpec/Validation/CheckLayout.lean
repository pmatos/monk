import VersoManual
import Koan.Validation.CheckLayout
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on checking the data layout, which
renders `Koan.Validation.CheckLayout` (ADR-2026-11-05-2012). Each block
explains declarations of that module and pins their fingerprint; the build
fails when the Lean changes under it.
-/

#doc (Manual) "Checking the data layout: readable blocks" =>

:::moduleDocs (fingerprint := "1638874268106878831")
:::

:::readable Koan.need Koan.need_eq_nil (fingerprint := "9440831212075602336")
*Definition: one problem unless a condition holds.* $`\mathrm{need}(c, P)`
is no problem when the condition $`c` holds, and the problem $`P`
otherwise. It gives no problem exactly when $`c` holds.
:::

:::readable Koan.MemLayout.problems Koan.MemLayout.problems_eq_nil (pin := Koan.MemLayout.ValidAlign) (fingerprint := "14550375300946562991")
*Definition: the check of an entry.* The check of the entry $`e` of memory
$`n` gives, in this order, a problem for each rule of a valid entry that
$`e` breaks: a number above the limit; a unit or pointers of no bits or of
more than the limit; the byte order $`\mathsf{big}`, which M1 does not
admit; and an alignment that is not a power of two within the limit. Each
problem starts "data layout: memory $`n`". The check gives no problem
exactly when $`e` is valid.
:::

:::readable Koan.DataLayout.problems Koan.DataLayout.problems_eq_nil Koan.DataLayout.decidableValid (fingerprint := "4050629313504443935")
*Definition: the check of a data layout.* The check of the layout $`L`
gives the problems of each entry, in order, then one problem for each
memory that $`L` declares again after its first entry. It gives no problem
exactly when $`L` is valid, so the validity of a layout can be decided.
:::

:::readable Koan.DataLayout.missing Koan.DataLayout.missing_eq_nil (fingerprint := "8558676379500519543")
*Definition: the memories that a layout misses.* The memories that the
layout $`L` misses among the types $`t^*` are the memories, in order, that
the types name and $`L` does not declare. There are none exactly when $`L`
has the memory of each type.
:::

:::readable Koan.memoryProblem Koan.memoryProblem_eq_none Koan.unitsProblem Koan.unitsProblem_eq_none Koan.addrsProblem Koan.addrsProblem_eq_none Koan.SymbolTable.memoryProblems Koan.SymbolTable.memoryProblems_eq_nil (fingerprint := "9257988576528780261")
*Definition: the check of a table's memories.* The check of the memories of
the symbol table $`T` in the layout $`L` gives one problem for each function
of $`T`, then for each item of a dialect's kind, and then for each
external declaration, whose types name a memory that $`L` misses. A function's types are those it states, then
those its ops carry in their attributes. The problem names the item's symbol and the first
memory it misses: "a type names memory $`n`, which the data layout does not
declare". Then it gives one problem for each function of $`T` whose ops
ask units of $`V` bits of a memory $`N` whose entry in $`L` has units of
$`U \ne V` bits; the problem names the function and the first such pair:
"an op writes values of $`V` bits into memory $`N`, whose units have $`U`
bits". Last it gives one problem for each function of $`T` whose ops ask
pointers of $`W` bits of a memory $`N` whose entry in $`L` is non-integral,
"an op turns pointers of memory $`N` into integers or back, but the memory
is non-integral", or has pointers of $`P \ne W` bits, "an op turns pointers
of memory $`N` into integers of $`W` bits or back, but its pointers have
$`P` bits". The check gives no problem exactly when the memories of $`T`
are in $`L`.
:::

:::readable Koan.SpanApart Koan.spansInOrder Koan.sortedSpans Koan.spansInOrder_iff Koan.pairwise_spanApart_iff Koan.Field.spans Koan.Field.pairwise_apart_iff (fingerprint := "11895717850890997104")
*Definition: spans that share no unit.* A span is an offset $`o` and a
number of units $`u`. Two spans are apart when one ends by the offset of
the other, $`o_1 + u_1 \le o_2` or $`o_2 + u_2 \le o_1`, or one takes no
units. A list of spans is in order when each ends by the offset of the
next. The sorted spans of a list are those that take units, sorted by
offset. No two spans of a list share a unit exactly when its sorted spans
are in order, so the check sorts once and compares neighbours, not every
pair, and takes no stack per span. The spans of a layout's fields are
their offsets and the units they take, and each two fields of a list are
apart exactly when each two of their spans are.
:::

:::readable Koan.Aggregate.decidableInLimits Koan.Aggregate.problem Koan.Field.problems Koan.Field.problems_eq_nil (fingerprint := "15625735357361884149")
*Definition: the check of a field.* Whether a layout is within its limits
can be decided, field by field, with no stack per field. A problem about the layout $`A` names its symbol. The
problems of a field $`F` at the offset $`o` of $`A` are one, "the field at
offset $`o` has a type that may not be a field: an integer, a float or a pointer",
when its type has no shape; and otherwise, in order, "the field at offset
$`o` is not a multiple of its type's alignment, $`a`", "the field at offset
$`o` has a type aligned to $`a` units, more than the layout's $`A`" and
"the field at offset $`o` ends past the layout's size, $`z`", each when $`F`
breaks that rule. A field has no problem exactly when it is placed.
:::

:::readable Koan.Aggregate.problems Koan.Aggregate.problems_eq_nil Koan.Aggregate.decidableValid (fingerprint := "16328318996727139136")
*Definition: the check of an aggregate's layout.* The problems of a layout
$`A` in a module whose data layout is $`\ell` are, in order: one when a
number of $`A` is above $`2^{64} - 1`; one when $`\ell` does not declare
its memory; one when its alignment is not valid; one when a type of $`A` is
not valid; one, as for a function, when a type of $`A` names a memory that
$`\ell` does not declare; the problems of each field, in order; and "two
fields of the layout share a unit" when the sorted spans of its fields are
not in order, that is when two fields are not apart. A layout
has no problem exactly when it is valid, so validity can be decided.
:::
