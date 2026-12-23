import VersoManual
import Koan.Execution.CallSteps
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on what a call step needs, which renders
`Koan.Execution.CallSteps` (ADR-2026-11-05-2012). Each block states a theorem
of that module in words, and in notation where it helps, and pins its
fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "What a call step needs: readable blocks" =>

:::moduleDocs (fingerprint := "1213537154689695448")
:::

:::readable Koan.HasPath.bind (pin := Koan.HasPath) (fingerprint := "8354061845829692564")
*Theorem: a sequence has a path when its parts have one.* A run may end in
more than one way, for example where $`\mathsf{freeze}` picks a value, so
a computation of a run stands for the set of the ways it can end: with a
result,
{ref "The-koan-specification--Execution--Outcomes-and-behaviours"}[stuck], or
with {ref "The-koan-specification--Execution--Poison-and-immediate-UB"}[UB].
A computation
{ref "The-koan-specification--Execution--Reading-a-run-path-by-path"}[has a path]
when that set is not empty: the run has some behaviour. The proof of
progress shows this for every step of a run.

Run $`x`, then run $`g` on the result of $`x`: this sequencing is written
$`x \mathbin{>\!\!>\!\!=} g`. If $`x` has a path, and $`g\,a` has a path
for every result $`a` that $`x` can end with, then
$`x \mathbin{>\!\!>\!\!=} g` has a path.

$$`x \text{ has a path} \;\wedge\; \bigl(\forall a.\ x \leadsto a \implies g\,a \text{ has a path}\bigr) \;\implies\; x \mathbin{>\!\!>\!\!=} g \text{ has a path}`

Here $`x \leadsto a` says that $`x` can end with the result $`a`. A path of
$`x` that ends stuck or with UB is already a path of the whole. For a call,
$`x` is the callee's run and $`g` what the caller does after it returns.
:::

:::readable Koan.Module.callable_iff_valid (fingerprint := "9782110648730416948")
*Theorem.* For a symbol and two type lists, validation and evaluation resolve a direct call in the same table. Its first matching function name supplies the exact signature. If there is no such definition, some declaration of that name must accept the argument and result lists.
:::

:::readable Koan.SymbolTable.declarations_of_and (fingerprint := "7245281937226597486")
*Lemma.* A declaration that accepts a call by two tests accepts it by the
first. So a call that validation admits by its types and its markers is a
call that the run resolves by its types alone.
:::

:::readable Koan.Module.func?_of_symbols (pin := Koan.Module.symbols) (pin := Koan.Module.func?) (fingerprint := "6288900704324466832")
*Theorem: the callee is found.* Suppose the
{ref "The-koan-specification--Validation--Scope-and-symbols"}[symbol table]
of a module $`M` gives the symbol $`s` the function type $`t^* \to r^*`.
Then $`M` has a function $`g` with symbol $`s`, and the search that a run
makes for $`s` finds it. $`g` is one of the functions of $`M`, its
parameters have the types $`t^*`, and its results the types $`r^*`.

$$`\begin{aligned} \mathrm{symtab}_M(s) = (t^* \to r^*) \implies \exists g.\ & \mathrm{lookup}_M(s) = g \,\wedge\, g \in \mathrm{funcs}(M) \\ & \wedge\, \mathrm{type}(g) = (t^* \to r^*) \end{aligned}`

Here $`\mathrm{symtab}_M(s)` is the type that the symbol table of $`M`
gives $`s`, $`\mathrm{lookup}_M(s)` the first function of $`M` whose
symbol is $`s`, which is the one a call of $`s` runs, $`\mathrm{funcs}(M)`
the functions of $`M`, and $`\mathrm{type}(g)` the types of the parameters
and results of $`g`.
:::

:::readable Koan.Module.tailTyped_of_symbols (fingerprint := "9982621582800899523")
*Theorem: a tail call of the table's type can reach its callee.* If the
symbol table of $`M` gives $`s` the function type $`t^* \to r^*`, then
$`\mathrm{tailTyped}_M(t^*, r^*)(s)`: $`s` is a function of $`M` that a
direct tail call passing $`t^*` from a caller whose results are $`r^*` can
reach.
:::

:::readable Koan.ReturnsTypes Koan.ReturnsTypes.bind Koan.ReturnsTypes.of_stuck Koan.ReturnsTypes.exhausted Koan.ReturnsTypes.ret Koan.ReturnsTypes.of_eq Koan.ReturnsTypes.callBody Koan.ReturnsTypes.tailBody (fingerprint := "3715347672382014740")
*Definition: returning values of given types.* A computation $`s` of a run
_returns values of the types_ $`t^*` when every path of $`s` that ends
with a return returns values whose types are $`t^*`. Paths that are stuck,
end with UB or
{ref "The-koan-specification--Execution--Fuel-and-progress"}[run out of fuel]
return nothing, so they place no condition.

Four facts follow, one for each way the interpreter builds a computation:

* $`x \mathbin{>\!\!>\!\!=} g` returns values of the types $`t^*` when
  $`g\,b` does for every result $`b` that $`x` can end with.
* A stuck computation has no path that returns, so it meets the condition
  for any $`t^*`.
* So does a run that has run out of fuel.
* A return of the values $`v^*` meets it when the types of $`v^*` are
  $`t^*`.
A computation that returns values of the types $`ts` returns values of
types equal to them. And what a
{ref "The-koan-specification--Execution--Where-a-call-starts-its-callee"}[call]
does once its callee is entered returns values of the types that its
callee's body returns, on any environment: the results it gives have the
types of the values the body returns.
A tail call's hop returns values of the types its callee's body returns.
:::

:::readable Koan.Func.runOps_returns (fingerprint := "4874594205743220416")
*Theorem: a function returns values of its result types.* Run any list of
ops in the context of a function $`f` and a module $`M`, from any
environment and with any amount of fuel. Every return of that run returns
values of the result types of $`f`. The
{ref "The-koan-specification--Execution--The-interpreter"}[interpreter]
checks the types of the values before it returns them, so this holds
whatever the ops do, in every dialect.
:::

:::readable Koan.Func.enter_ok (pin := Koan.Func.enter) (fingerprint := "14234412156039307520")
*Theorem: the callee starts.* Let the entry block $`e` of a function $`f`
declare no arguments, and let the values $`v_1, \dots, v_n` have the types
of the parameters $`p_1, \dots, p_n` of $`f`. Then entering $`f` with them
succeeds: the run starts at the first op of $`e`, with each parameter bound
to its value.

$$`\mathrm{enter}_f(v_1, \dots, v_n) = \mathsf{ok}\bigl(\mathrm{body}(e),\ [p_1 \mapsto v_1, \dots, p_n \mapsto v_n]\bigr)`
:::

:::readable Koan.Func.scoped_results (pin := Koan.Env.Scoped) (fingerprint := "5300677546735277838")
*Theorem: an op's results join the scope.* Let $`f` be a
{ref "The-koan-specification--Validation--The-general-rules"}[valid function],
$`b` one of its blocks, and $`i` the index of an op of $`b`. Take an
environment that
{ref "The-koan-specification--Execution--Scope-along-a-run"}[holds every value in scope]
at that op. Binding the op's
results to values of their types gives an environment that holds every
value in scope at the next op, at index $`i + 1`.
:::
