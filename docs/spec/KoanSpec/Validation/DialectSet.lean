import VersoManual
import Koan.Validation.DialectSet
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on a module's dialect set, which renders
`Koan.Validation.DialectSet` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "A module's dialect set: readable blocks" =>

:::moduleDocs (fingerprint := "15749884631504282101")
:::

:::readable Koan.opDialects Koan.Operation.wordDialects Koan.Func.wordDialects Koan.DialectItem.wordDialects Koan.Aggregate.wordDialects Koan.Extern.wordDialects (fingerprint := "17249229240856352565")
*Definition: the dialects that a function's words name.* The dialects of an
op instance $`p` are those of its name and then those of its attributes:

$$`\mathrm{dialects}(p) = \mathrm{dialect}(\mathrm{opname}(p)) \mathbin{+\!\!+} \mathrm{dialects}(\mathrm{opattrs}(p))`

where a bare name gives none. The dialects of an op are those of its op
instance, then the dialect of the kind of each of its regions that names
one, in order: a region kind's word joins the dialect set
(ADR-2026-11-10-1941). The dialects of a function $`f` are, in order, those
of the words of each type that $`f` states, its result types and the type
of each value it defines, and then those of each op of its blocks, at any
depth. The dialects of an item $`i` of a dialect's kind are, in order, the
dialect of its kind, those of the words of each type that $`i` states, and
those of its attributes: a kind of item's word joins the dialect set too
(ADR-2026-11-09-1543). The dialects of an aggregate's layout are those of
the words of the type of each of its fields, in order
(ADR-2026-11-16-1546), and those of an external declaration are those of
the words of each type it states, its parameters' then its results', in
order (ADR-2026-11-09-1547).
:::

:::readable Koan.SymbolTable.InDialectSet Koan.Module.InDialectSet (fingerprint := "6821714116791063192")
*Definition: a module keeps to its dialect sets.* A
{ref "The-koan-specification--Validation--Scope-and-symbols"}[symbol table]
$`T` of a module of the dialect $`d` keeps to its dialect set
$`\mathrm{dialects}(T)` when

* every dialect $`x \in \mathrm{dialects}(T)` is in $`\mathrm{names}(d)`:
  the table names only dialects that $`d` holds, and never the core, whose
  name is in no set;
* for every function $`f` of $`T`, every dialect that the words of $`f`
  name is in $`\mathrm{dialects}(T)`;
* for every item $`i` of a dialect's kind of $`T`, every dialect that the
  words of $`i` name is in $`\mathrm{dialects}(T)`;
* for every aggregate's layout $`A` of $`T`, every dialect that the words
  of $`A` name is in $`\mathrm{dialects}(T)`;
* for every external declaration $`e` of $`T`, every dialect that the words
  of $`e` name is in $`\mathrm{dialects}(T)`.

A module $`m` keeps to its dialect sets when each of its tables does: its
own, and that of each nested module, at any depth. A nested module's set is
its own, not its parent's (ADR-2026-11-10-1510). So a table that names no
dialect writes only the core's words, whatever its parent names, and a
parent's set does not name the dialects of a nested module's set.
:::

:::readable Koan.Func.setProblems Koan.DialectItem.setProblems Koan.Aggregate.setProblems Koan.Extern.setProblems Koan.SymbolTable.setProblems Koan.Module.setProblems (fingerprint := "15883990600319612827")
*Definition: the check of a module's dialect sets.* The check of a table
gives, in order: "the dialect set names $`x`, which is not a known dialect"
for each dialect $`x` of its set that $`d` does not hold; then, for each of
its functions, one problem when its words name a dialect outside the set:
"the function writes a word of the dialect $`x`, which the module's dialect
set does not name", for the first such dialect $`x` in the order of the
function's words; then, for each of its items of a dialect's kind, in the
same way, "the item writes a word of the dialect $`x`, which the module's
dialect set does not name"; then, for each of its aggregates' layouts, in
the same way, "the layout writes a word of the dialect $`x`, which the
module's dialect set does not name"; then, for each of its external
declarations, in the same way, "the declaration writes a word of the
dialect $`x`, which the module's dialect set does not name". The check of a
module gives the problems of each of its tables, in order.
:::

:::readable Koan.find?_not_mem_eq_none Koan.SymbolTable.setProblems_eq_nil_iff Koan.Module.setProblems_eq_nil_iff (fingerprint := "13812464389200797690")
*Theorem: the check decides the rule.* For every table $`T`, the check of
its dialect set gives no problem exactly when $`T` keeps to its set, and so,
for every module $`m`:

$$`\mathrm{setProblems}(m) = [\,] \iff m \text{ keeps to its dialect sets}`

A function's one problem, or an item's, stands for every word outside the
set: the check finds the first, and there is none exactly when every word
is in the set.
So whether a module keeps to its sets can be decided.
:::

:::readable Koan.Module.ValidInSet Koan.Module.allProblems (fingerprint := "4824102288279120977")
*Definition: a module that passes validation, and all its problems.* A
module passes validation with its dialect set when it is valid and keeps to
its set. Its problems are those of the validation check, then those of its
dialect set. `koan-ref validate` and `monk verify` report both.
:::

:::readable Koan.Module.allProblems_eq_nil_iff (fingerprint := "12141682732536767411")
*Theorem: a module has no problem exactly when it passes validation.* For
every module $`m` of a dialect whose rules are decidable,

$$`\mathrm{allProblems}(m) = [\,] \iff m \text{ is valid and keeps to its dialect set}`

So whether a module passes validation with its dialect set can be decided.
:::
