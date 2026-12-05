import VersoManual
import Koan.Execution.Lawful
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on what the lawful class gives, which
renders `Koan.Execution.Lawful` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "What the lawful class gives: readable blocks" =>

:::moduleDocs (fingerprint := "10382700897322058830")
:::

:::readable Koan.Func.Valid.typesValid (pin := Koan.TypesValid) (pin := Koan.Func.Valid) (pin := Koan.Func.OpValid) (fingerprint := "11813530120943612966")
*Theorem: every op of a valid function is a valid op instance.* In every
dialect with its validation rules, let the function $`f` be
{ref "The-koan-specification--Validation--The-general-rules"}[valid]
in a context $`C`. Then every op of every block of $`f` has an
{ref "The-koan-specification--Abstract-syntax--Dialects"}[op instance]
{ref "The-koan-specification--Validation--The-general-rules"}[whose types validation accepts]:
each of its operand types and each of its
result types is a valid type of the dialect.

Validation checks each operand's type against the type of the value it
names, gives each result the type of a value that $`f` defines, and
accepts only valid types among the types that $`f` states. The poison
obligations speak only of such op instances (ADR-2026-10-29-2006), so
this is what lets them speak for every op of a valid module.
:::

:::readable Koan.Func.Valid.opsMonotone (pin := Koan.Func.OpsMonotone) (pin := Koan.TypesValid) (fingerprint := "14133171066960675412")
*Theorem: in a dialect monotone at valid op instances, a valid function
has monotone ops.* In every dialect with its validation rules and a
refinement of its values, suppose that every op instance whose types
validation accepts, and that is a terminator or has no callee, is
{ref "The-koan-specification--Execution--Poison-classes"}[monotone], and
that every such instance whose callee is picked has a monotone rule to
pick it. Then
every function that is valid in some context has
{ref "The-koan-specification--Execution--Returns-and-UB___-followed-back"}[monotone ops].

The general refinement theorems ask monotonicity only of the ops that a
run can reach (`docs/decisions/semantics-refinement.md#the-ops-a-run-reaches`), and those are valid op instances in
a valid module, by the previous theorem.
:::

:::readable Koan.Func.progress_of_lawful (pin := Koan.LawfulDialectPoison) (pin := Koan.Progress) (fingerprint := "14281095079727479981")
*Theorem: in a lawful dialect, a function of a module whose functions are
valid and run within it has progress.* Let the dialect be
{ref "The-koan-specification--Execution--Poison-classes"}[lawful]: its
valid op instances meet the poison obligations, among them that each one
that is a terminator or has no callee is total, and that each rule that
picks a callee is total. Let every function of the
module $`M` be valid in a context $`C`, and run within $`M`, as the
section on
{ref "The-koan-specification--Execution--Progress-with-calls"}[progress with calls]
asks. Then for every function $`f` of $`M` and every argument vector $`a`
of its parameter types, the runs of $`f` on $`a` have
{ref "The-koan-specification--Execution--Fuel-and-progress"}[progress]:
an outcome at every budget. Calls and recursion are included.

Progress with calls asks totality of every terminator and every op with
no callee of the module, and of every rule that picks a callee, and the
class gives it, since each is a valid op
instance. No path of such a run is stuck either, whatever its ops do, as
that section proves.

The core dialect is not lawful in the set monad, since
$`\mathsf{alloca}`, the loads and stores, $`\mathsf{fieldaddr}`,
$`\mathsf{globaladdr}`, $`\mathsf{funcaddr}`, the copies and moves, the fills,
$`\mathsf{ptr\_expose}` and $`\mathsf{ptr\_from\_int}` have no rule there, so this
theorem does not apply to
it. Progress for every function of a valid core module is stated with
memory, in the section on
{ref "The-koan-specification--Memory--Core-functions-with-memory"}[core functions with memory].
:::

:::readable Koan.Func.runs_args_isRefinedBy_of_lawful (pin := Koan.LawfulDialectPoison) (fingerprint := "12210142097030483618")
*Theorem: refined arguments, by the lawful class alone.* In every
{ref "The-koan-specification--Execution--Poison-classes"}[lawful] dialect, let every function of the module $`M` be valid in a context
$`C`. Then for every function $`f` of $`M` and all argument vectors $`a`
and $`a'` of its parameter types with $`a_i \sqsubseteq a'_i` for each
$`i`, a poison replaced by any value for example:

$$`\mathrm{obs}(F_M(a)) \sqsubseteq \mathrm{obs}(F_M(a'))`

where $`F_M(a)` is the runs of $`f` in $`M` on $`a`. Calls and recursion
are included. The class makes every terminator and every op with no
callee monotone at valid op instances, and every rule that picks a
callee, so every function of $`M` has
{ref "The-koan-specification--Execution--Returns-and-UB___-followed-back"}[monotone ops], and the theorem of
{ref "The-koan-specification--Execution--Refined-arguments"}[refined arguments]
applies.

For the core dialect, which is not lawful in the set monad, refined
arguments for every function of every core module are stated with memory,
in the section on
{ref "The-koan-specification--Memory--Core-functions-with-memory"}[core functions with memory].
:::

:::readable Koan.Func.runs_replaceBody_isRefinedBy_of_lawful (pin := Koan.LawfulDialectPoison) (pin := Koan.FuncRuns.IsRefinedBy) (fingerprint := "17427622131610741548")
*Theorem: congruence in the callee, by the lawful class alone.* In every
{ref "The-koan-specification--Execution--Poison-classes"}[lawful] dialect whose refinement of values is reflexive and transitive,
let $`M` be a
{ref "The-koan-specification--Validation--The-general-rules"}[valid module],
$`g` a function of $`M` with the symbol $`s` whose parameter types have
finitely many argument vectors, and $`b` a region. Let the runs of
$`g[s \leftarrow b]` in $`M[s \leftarrow b]` refine the runs of $`g` in
$`M`. Then for every function $`f` of $`M`, the runs of
$`f[s \leftarrow b]` in $`M[s \leftarrow b]` refine the runs of $`f` in
$`M`, whatever the new body. Calls and recursion are included.

Here $`M[s \leftarrow b]` is $`M` with the body $`b` in place of the body
of its function $`s`, as in the section on
{ref "The-koan-specification--Execution--Replacing-a-body"}[replacing a body].
The section on
{ref "The-koan-specification--Execution--Replacing-a-callee"}[replacing a callee]
asks monotone ops only of the old module's functions, which
are valid, so the class gives them, and the new body need not be valid.

For the core dialect, which is not lawful in the set monad, congruence in
the callee for every callee of a valid core module is stated from given
memories, in the section on
{ref "The-koan-specification--Memory--Congruence-in-a-core-callee"}[congruence in a core callee].
:::
