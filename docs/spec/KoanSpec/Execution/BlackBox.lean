import VersoManual
import Koan.Execution.BlackBox
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on calls as black boxes, which renders
`Koan.Execution.BlackBox` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Calls as black boxes: readable blocks" =>

:::moduleDocs (fingerprint := "12070841095979943464")
:::

:::readable Koan.HVector.cast Koan.HVector.toDVals_cast Koan.HVector.forall₂_cast (fingerprint := "1762472306459042449")
*Definition and theorems: a vector seen at equal types.* Proof plumbing.
A vector of values of the types $`t^*` can be seen as a vector of the
types $`t'^*` when $`t^* = t'^*`. Seen so, it gives the same list of typed
values, and two vectors related position by position stay related. The
proofs below need it where a call's operand types are only known to equal
a callee's parameter types.
:::

:::readable Koan.SomeUB Koan.Allowed (fingerprint := "12418921366178532865")
*Definitions: UB at some budget, and a source that allows a path of the
target.* The proofs of the
next sections compare a run of ops in a source module with a run in a
target module. The source is taken at every budget: $`S_N` is its run with
$`N` steps of fuel. Then $`S` _hits UB at some budget_ when
$`\mathsf{ub}~r \in S_N` for some budget $`N` and reason $`r`, and $`S`
_allows_ an end $`e'` of the target as follows:

* a return $`\mathsf{ret}~(u'^*, k')` when $`S` hits UB at some budget, or
  $`\mathsf{ret}~(u^*, k) \in S_N` for some budget $`N`, some steps $`k`
  and values with $`u^* \sqsubseteq u'^*`;
* $`\mathsf{ub}~r'` when $`S` hits UB at some budget;
* $`\mathsf{fuel\_exhausted}`, and a stuck end, always: they ask nothing
  here.

This is the
{ref "The-koan-specification--Execution--Refinement"}[refinement of outcomes],
read for one path: UB of the source allows anything, and a return of the
target must return values that refine one of the source's. The budget of
the source is free, because the source may take more or fewer steps than
the target. Running out of fuel is handled apart, in the section on
{ref "The-koan-specification--Execution--Running-out-of-fuel___-followed-back"}[running out of fuel].
:::

:::readable Koan.BlackBox (fingerprint := "6904870692127619201")
*Definition: a black box.* Let $`M` be a source module and $`M'` a target
module, $`g` a function run in $`M` and $`g'` one run in $`M'`, and
$`\beta` a budget. The pair $`(g, g')` is a _black box_ with the bound $`\beta` when:

* _same parameters_: the parameter types of $`g'` are those of $`g`;
* _same results_: the result types of $`g'` are those of $`g`, and so are
  its result attributes, so a proper tail call (ADR-2026-11-09-1553) that
  may name or pick one may name or pick the other;
* _refines_: on all argument vectors $`a` and $`a'` of those types with
  $`a_i \sqsubseteq a'_i` for each $`i`, the
  {ref "The-koan-specification--Execution--Outcomes-and-behaviours"}[observable behaviour]
  of the runs of $`g'` in $`M'` on $`a'` refines that of $`g` in $`M` on
  $`a`;
* _bounded_: on each argument vector $`a'`, either $`g'` in $`M'` runs out
  of fuel at every budget, or it runs out of fuel at no budget
  $`m \geq \beta`.

A call of $`g` in the source that the target runs as a call of $`g'` is
compared through these facts about the whole runs, without looking inside
them. That is what lets a callee's body change: the new body may take a
thousand steps where the old one took one, or the other way round. The
bound is what the section on
{ref "The-koan-specification--Execution--Running-out-of-fuel___-followed-back"}[running out of fuel]
needs to relate the two budgets.
:::

:::readable Koan.CallsRefined (fingerprint := "4453192792468228266")
*Definition: the target runs each call as the source does.* For modules
$`M` and $`M'` and a bound $`\beta`, every symbol $`s` names the same
function in both, $`\mathrm{lookup}_{M'}(s) = \mathrm{lookup}_M(s)`, or
$`M` has a function $`g = \mathrm{lookup}_M(s)` and $`M'` a function
$`g' = \mathrm{lookup}_{M'}(s)` such that $`(g, g')` is a black box with
the bound $`\beta`. And $`M'`
{ref "The-koan-specification--Execution--The-external-call-rule"}[declares]
no symbol for types that $`M` does not declare it for, so that a call
that goes to the external-call rule in $`M'` goes to it in $`M` too.
$`M` may declare more: where only $`M` declares a symbol, a call to it is
stuck in $`M'`, and a stuck path asks nothing. And $`M'` can call each
symbol that $`M` can, at the same types
($`\mathrm{callable}_M(t^*, r^*)(s) \implies \mathrm{callable}_{M'}(t^*, r^*)(s)`),
so that the rule of an op that picks its callee, given what the target
can call, picks in the target no less than in the source (#48). Here
$`\mathrm{lookup}_M(s)` is the function that a call of $`s` runs in $`M`,
as the
{ref "The-koan-specification--Execution--The-interpreter"}[interpreter]
finds it.

A call of the same function is followed into its callee step by step; a
call of a black box is compared by the black box's facts. With no black
box, $`M'` is $`M`, which is the case of refined arguments.
:::

:::readable Koan.CallsRefined.ext Koan.CallsRefined.results Koan.CallsRefined.tailCallable (pin := Koan.Module.func?_none_of_calls) (fingerprint := "4667085902901386045")
*Theorem: a call to a declaration in the target is one in the source.*
When $`M'` runs each call as $`M` does, a symbol that names no function of
$`M'` and that $`M'` declares for the types $`\vec{t}` and $`\vec{r}`
names no function of $`M`, and $`M` declares it for those types too: the
call goes to the external-call rule in both.
A symbol names, in both modules, functions of the same result types and
result attributes, so the target can tail-call each symbol that the source
can (ADR-2026-11-09-1553).
:::

:::readable Koan.Ev.addLeft Koan.Func.call_cont (pin := Koan.Ahead) (fingerprint := "4383320829707745096")
*Definition and theorem: a caller goes on after its callee at the sum of
their budgets.*
For an end $`e` of a run of ops, $`e + k` is $`e` with $`k` more steps
left when it is a return, $`\mathsf{ret}~(u^*, i + k)` for
$`\mathsf{ret}~(u^*, i)`, and $`e` itself otherwise.

Let the call step of the
{ref "The-koan-specification--Execution--The-ways-a-step-goes-on"}[eighth way]
apply to the first op $`o` of $`o\,o'^*`: $`o` owns no region of the
core's kind, the values
$`v^*` of its operands are found in $`E`, $`o` is not a terminator and,
with $`n` steps after its own,
{ref "The-koan-specification--Execution--The-callee-of-a-call"}[calls]
the symbol $`s` on the arguments $`a^*` with $`n'` steps,
$`g = \mathrm{lookup}_M(s)`, and entering $`g` with $`a^*` starts at the
ops $`p^*` in the environment $`G`. Let
$`\mathsf{ret}~(u^*, k) \in \mathrm{run}_M(N_1, g, G, p^*)`, with the
types of $`u^*` the result types of $`o` and as many values as the names
$`x^*` of its results. Let $`e`, neither stuck nor
$`\mathsf{fuel\_exhausted}`, be an end of
$`\mathrm{run}_M(N_2, f, [x^* \mapsto u^*] \cdot E, o'^*)`. Then

$$`e + k \in \mathrm{run}_M(N_1 + (n - n') + N_2 + 1, f, E, o\,o'^*)`

Given $`N_2` more steps, the callee returns the same values and leaves
$`N_2` more, as the section on
{ref "The-koan-specification--Execution--The-runs-of-a-function___-and-fuel-monotonicity"}[the runs of a function]
proves; the rest then runs with $`k + N_2` steps, which is $`k` more than
it needed, and ends the same way, leaving $`k` more. An op that picks its
callee spends one more step, $`n - n' = 1`, for its call. A call adds the
budgets of its parts, which the refinement proofs use to put a source's
budget together from its callee's budget and that of the rest of the
caller's ops after the call.
:::

:::readable Koan.Func.run_inv Koan.Func.runs_ret_inv Koan.Func.runs_ub_inv Koan.Func.runs_exh_inv Koan.Func.runs_of_runOps (pin := Koan.Func.run) (pin := Koan.Func.runs) (pin := Koan.Ev.dropLeft) (fingerprint := "12486181272255303930")
*Theorems: the run of a function is the run of its entry block.* For a
function $`g` run in a module $`M`, an argument vector $`a` of its parameter
types and a budget $`N`, the
{ref "The-koan-specification--Execution--The-interpreter"}[run of the function]
enters $`g` with $`a`, then runs the ops it starts at, and drops the steps
that a return leaves. So:

* a path of the run of $`g` that is not stuck starts, at some ops $`p^*`
  in some environment $`G`, and is a path of $`\mathrm{run}_M(N, g, G, p^*)`
  with the steps left dropped;
* in particular, when the
  {ref "The-koan-specification--Execution--The-runs-of-a-function___-and-fuel-monotonicity"}[runs] of $`g`
  at $`N` on $`a` return $`u^*`, hit $`\mathsf{ub}~r`, or run out of
  fuel, $`g` starts, at $`p^*` in $`G`, and $`\mathrm{run}_M(N, g, G, p^*)`
  returns $`u^*` with some steps $`k` left, hits $`\mathsf{ub}~r`, or runs
  out of fuel;
* conversely, when $`g` starts at $`p^*` in $`G`, every end $`e` of
  $`\mathrm{run}_M(N, g, G, p^*)`, with the steps left dropped, is an end
  of the runs of $`g` at $`N` on $`a`.

This is the bridge between the black box's facts, which speak of whole
functions, and the proofs, which follow runs of ops.
:::

:::readable Koan.BlackBox.sig (pin := Koan.Func.enter) (fingerprint := "17754872131561880374")
*Theorem: a call that enters a black box's target passes arguments of the
source's parameter types.* Let $`(g, g')` be a black box. If entering
$`g'` with the typed values of a vector of the types $`t^*` starts, then
$`t^*` are the parameter types of $`g`. Entering checks the arguments'
types against the parameters', and the black box gives $`g'` the
parameter types of $`g`.
:::

:::readable Koan.BlackBox.allowed (pin := Koan.Allowed) (pin := Koan.SomeUB) (pin := Koan.BlackBox) (fingerprint := "7573848979973812897")
*Theorem: a black box's source allows what its target does.* Let
$`(g, g')` be a black box from $`M` to $`M'`, and let the vectors of
values $`a` and $`a'`, of the same types, satisfy $`a_i \sqsubseteq a'_i`
for each $`i`. Let entering $`g'` with $`a'` start at $`p'^*` in $`G'`,
and let $`e'`, neither stuck nor $`\mathsf{fuel\_exhausted}`, be an end of
$`\mathrm{run}_{M'}(n, g', G', p'^*)`. Then entering $`g` with $`a`
starts, at some $`p^*` in some $`G`, and the source
$`N \mapsto \mathrm{run}_M(N, g, G, p^*)` allows $`e'`: it hits UB at
some budget, or $`e'` returns values that refine values that the source
returns at some budget.

The target's path is a return or UB of the runs of $`g'`, so the
black box's refinement gives an outcome of $`g` that allows it: UB at some
budget, or a return of values that $`g'`'s refine. The theorem reads that
outcome back as a path of $`g`'s entry block. It is the step at which the
proof of the next section crosses a black-box call.
:::
