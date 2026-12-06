import VersoManual
import Koan.Execution.RunItems
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the items a run gives each op, which
renders `Koan.Execution.RunItems` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "The items a run gives each op: readable blocks" =>

:::moduleDocs (fingerprint := "17429539037879755616")
:::

:::readable Koan.FieldPlace Koan.LayoutPlace Koan.StartAlloc Koan.RunItems Koan.StartAlloc.placedId Koan.RunItems.globalAt Koan.RunItems.funcAt Koan.RunItems.empty Koan.RunItems.withAddrs Koan.RunItems.withResolvers (pin := Koan.Memory.Policy.canonical) (pin := Koan.Memory.Resolver.canonical) (fingerprint := "9068060169929003506")
*Definition: the items a run gives each op.* An op may name an item of
its module by its symbol, as `call` names a function. A run gives each
op's rule the items that ops name, beside each memory's layout entry (the
human's ruling of 2026-11-16 on pmatos/funk#236). Today these are the
{ref "The-koan-specification--Validation--The-data-layout___s-rules"}[aggregates' layouts]:
$`L.\mathrm{layout}(s)` is the layout with the symbol $`s`, if there is
one, given as its memory, its size, its alignment and its placed fields.
A placed field is its offset $`o`, its step $`t` from one element to the
next, and its count $`c^?` when it is a repeated field, so its element
$`i` starts at $`o + i \cdot t`. The empty record gives no item.

The record lists the exported global symbols of this table. At return, each
symbol names its global allocation in the run’s memory. If multiple numbers
name that memory, all their preceding allocations count towards the placed id.
For example, when memories 0 and 1 share a run memory, the second of two
globals at the start of those numbered memories occupies block 1. Both
global and function addresses use this placement. An id beyond the starting
allocations retains its distance past their end.

The record also carries the run's
{ref "The-koan-specification--Memory--Address-policies"}[address policy]
for each memory, by its number in the data layout: $`L.\mathrm{addrs}(n)`.
It is no item of the module, and it is the canonical policy unless the run
says otherwise, so the empty record and a module's own items give it. The
spec's runs replace it by every policy in turn
({ref "The-koan-specification--Memory--Runs-under-every-address-policy"}[runs under every policy]):
$`L[\mathrm{addrs} := g]` is $`L` with the policies $`g`.

It carries the run's
{ref "The-koan-specification--Memory--Address-resolvers"}[address resolver]
for each memory too, $`L.\mathrm{resolvers}(n)`, the canonical resolver
unless the run says otherwise, and $`L[\mathrm{resolvers} := k]` is $`L` with
the resolvers $`k`. The spec's runs replace it by each resolver that they
keep.

Last, the record lists the allocations the run starts with,
$`L.\mathrm{starts}`, in order, none unless the run says otherwise. A
starting allocation $`(n, k, \alpha, c, \vec{x})` lives in the memory
that the data layout numbers $`n`: it has the kind $`k`, the alignment
$`\alpha`, it is constant when $`c` is, and $`\vec{x}_u` are its units in
a memory of $`u`-bit units. Each global of the run's table gives one
({ref "The-koan-specification--Memory--The-memories-a-run-starts-with"}[the memories a run starts with]),
and each definition and external declaration another, of the kind `function` (the human's ruling of
2026-11-19 on #48, Q1). With them, $`L.\mathrm{global}(s)` gives where
the global with the symbol $`s` starts, if there is one: its memory's
number $`m` and its allocation's id in that memory, which
$`\mathsf{globaladdr}` reads (#49), and $`L.\mathrm{func}(f)` where the
definition or external declaration with the symbol $`f` starts, its allocation's id in memory 0,
which $`\mathsf{funcaddr}` reads (#48); none unless the run says
otherwise. Back the other way, $`L.\mathrm{functionAt}(a)` gives the
callable symbol whose allocation in memory 0 has the id $`a`, if there is one.
An indirect call reads it through placement (`RunItems.placeFunctions`):
it first maps the pointer's id in the run memory back to the id in memory
0 that placement gave it.

The record is the same for every dialect: its numbers count units of a
memory of the module, and a step is already rounded, so no rule needs a
dialect's types to read it, and a sum gives it to both its sides as it
is. Every obligation and guarantee of the semantics with memory holds for
every record $`L`, with no hypothesis on it, and so for every address
policy. So an item that an op
names, the address of a global (#49) or of a function (#48), is a new
field of this record, and the statements of those obligations and
guarantees stay as they are.
:::

:::readable Koan.Field.place Koan.Aggregate.place Koan.Global.startId? Koan.InitPiece.startUnits Koan.Global.start Koan.funcStart Koan.RunItems.ofTable Koan.Module.runItems (pin := Koan.Field.shape) (pin := Koan.roundUp) (pin := Koan.InitPiece.unitCount) (pin := Koan.Memory.encodePtr) (fingerprint := "6559628197921606735")
*Definition: the items of a table.* In the memory $`n` of a module whose
data layout is $`l`, a field of the type $`t` is placed at its offset,
with its count, and with the step $`\mathrm{roundUp}(u, a)`, where one
value of $`t` takes $`u` units aligned to $`a`; a type that may not be a
field has no units, and so a step of $`0`. A layout is placed by placing
each of its fields in its own memory.

A global $`g` of $`T` starts as the allocation of kind `global` in its
memory $`n`, with its alignment and its constness. Its units are its
initializer's pieces in order, cut to its size $`S`, then zeros up to
$`S` (the human's ruling of 2026-11-20 on #49, Q1): $`\mathsf{units}(U,
\ldots)` gives each $`U` cut to $`u` bits, $`\mathsf{zeros}(N)` gives
$`N` zeros, and $`\mathsf{addr}(@s, K)` gives the pointer to the global, defined function
or external declaration $`@s` of $`T` plus $`K` as a store of it writes it, $`\mathrm{encodePtr}`
of the memory $`m` of $`@s`, in the $`\mathrm{unitCount}` units that
validation counts, the units of $`m`'s pointer width in memory $`n`. That
pointer has the target's starting allocation as provenance. A global's
id is its place among the globals in its memory. A function's id counts
the globals in memory 0 and the definitions and declarations of $`T`
before it. An address
with no such target gives no units and fails validation.

A function of $`T` starts as the allocation of kind `function` in memory
0, aligned to 1, constant, and with no units, so that every access through
its address is out of bounds (the human's ruling of 2026-11-19 on #48,
Q1).

A run of a function of the symbol table $`T` gives each op the first
layout of $`T` with each symbol, placed, under the canonical policy and
resolver, and starts with the allocation of each global of $`T`, in $`T`'s
order, then those of its definitions in order, followed by its external declarations in order: the
items of its own table, not those of a table nested in it or around it
(the human's ruling of 2026-11-20 on #49, Q3). It places each global of
$`T` as an address in an initializer reads it: the first global of $`T`
with a symbol, in its memory, at its place among the globals of $`T` in
that memory. It places the first definition or external declaration of
$`T` with a symbol $`f` in memory 0, after the globals of $`T` in memory
0, at its place among the callable symbols of $`T`, its definitions and
then its declarations (`callableId?`): the $`i`th definition, counted from
0, of a table with $`g` globals in memory 0 has the id $`g + i`, and with
$`d` definitions the $`j`th declaration has the id $`g + d + j`. An
address in a global's initializer reads the same ids; it names a global, a
definition or a declaration, as validation reads it (`Global.targetMem?`).
The items also list, in the order of $`T`, the symbols of the globals of
$`T` with export linkage, which the observer reaches at a return (#49). A
module's own
items,
$`\mathrm{items}(M)`, are those of its own table, in its data layout:
the items that the runs the modes report give each op.
:::

:::readable Koan.LayoutPlace.ref Koan.RunItems.ofTable_ref (pin := Koan.SymbolTable.layouts) (pin := Koan.LayoutRef) (fingerprint := "11625296369395491309")
*Definition and theorem: a run gives an op the layout that validation
checks it against.* What the rule of an op sees of a placed layout is its
memory and the count of each of its fields. For every data layout $`l`,
table $`T` and symbol $`s`, the layout that a run of a function of $`T`
gives an op for $`s`, seen so, is the layout of $`s` that
{ref "The-koan-specification--Validation--Scope-and-symbols"}[validation]
reads, $`\mathrm{layouts}_T(s)`: both are the first layout of $`T` with
that symbol, or none. So an op that validation accepts in $`T` finds, in
every run, a layout of $`s` of the memory and with the fields it was
checked against.
:::

:::readable Koan.RunItems.ofTable_globalMem (pin := Koan.SymbolTable.globalMems) (pin := Koan.Global.startId?) (fingerprint := "1223658742621636464")
*Theorem: a run gives an op the global that validation checks it
against.* For every data layout $`l`, table $`T` and symbol $`s`, the
memory in which a run of a function of $`T` places the global $`s` is the
memory that
{ref "The-koan-specification--Validation--Scope-and-symbols"}[validation]
reads for it, $`\mathrm{globals}_T(s)`: both are the first global of $`T`
with that symbol, or none. So a $`\mathsf{globaladdr}` that validation
accepts in $`T` finds, in every run, a global of $`s` in the memory it
was checked against.
:::

:::readable Koan.RunItems.ofTable_func Koan.RunItems.ofTable_functionAt Koan.RunItems.ofTable_func_ne (pin := Koan.SymbolTable.symbols) (fingerprint := "4067350357081281329")
*Theorems: a run gives each function of the table an allocation of its
own.* For every data layout $`l`, table $`T` and symbol $`f`, a run of a
function of $`T` places $`f` exactly when
{ref "The-koan-specification--Validation--Scope-and-symbols"}[validation]
finds a definition or external declaration of $`T` with that symbol. Looking up the resulting id returns that same symbol. So a
$`\mathsf{funcaddr}` that validation accepts in $`T` finds its function's
allocation in every run. And two different symbols are placed at two
different allocations, so two functions' addresses are different pointers.
:::
