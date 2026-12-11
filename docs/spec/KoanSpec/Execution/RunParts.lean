import VersoManual
import Koan.Execution.RunParts
import Koan.Validation.Rules
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the parts of a run, which renders
`Koan.Execution.RunParts` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "The parts of a run: readable blocks" =>

:::moduleDocs (fingerprint := "14692406648758553287")
:::

:::readable Koan.HVector.toDVals (pin := Koan.DVal) (fingerprint := "10407659912564991267")
*Definition: the typed values of a vector.* For values $`v_1, \dots, v_n`
of the types $`t_1, \dots, t_n`, the list of pairs
$`(t_1, v_1), \dots, (t_n, v_n)`: each value with its type. An op's
semantics takes and gives values of the types that its
{ref "The-koan-specification--Abstract-syntax--Dialects"}[signature] fixes,
while an environment and a return hold typed values; this turns the one
into the other.
:::

:::readable Koan.Env Koan.stuck Koan.Env.value Koan.Env.bind (pin := Koan.Stuck) (pin := Koan.DVal) (pin := Koan.Func.Valid) (fingerprint := "4404170041285423422")
*Definition: environments, being stuck, looking a name up and binding
names.* An _environment_ $`E` is a list of the values a run has defined,
each a name with a typed value, $`x \mapsto (t, v)`, the latest first.

* A path that is _stuck_ ends with a reason, text for people that says
  which check failed. The reasons below write names as the text format
  does, such as `%x` and `^l`.
* $`E(x)`, the value of the name $`x`, is the value of the first pair for
  $`x` in $`E`: its latest definition. When $`E` has none, the path is
  stuck: "`%x` is not defined".
* Binding the names $`x_1, \dots, x_n` to the typed values
  $`w_1, \dots, w_k` gives, when $`n = k`, the environment
  $`[x_1 \mapsto w_1, \dots, x_n \mapsto w_n] \cdot E`: the new pairs in
  front of $`E`. When $`n \neq k`, the path is stuck, with a reason that
  the caller gives.

A {ref "The-koan-specification--Validation--The-general-rules"}[valid function]
defines each name once, so its latest definition is its only one along a
path. The latest first matters for loops: a block that
runs again binds its arguments and results again, and the new values hide
the old ones. Being
{ref "The-koan-specification--Execution--Outcomes-and-behaviours"}[stuck]
is how the interpreter ends a path that validation rules out.
:::

:::readable Koan.Env.operands (pin := Koan.Env.value) (fingerprint := "13030049559854974207")
*Definition: the operands of an op.* For the operand types
$`t_1, \dots, t_n` of an op and the names $`x_1, \dots, x_k` of its
operands, the values of the operands in an environment $`E` are
$`(v_1, \dots, v_n)` when $`k = n` and each $`E(x_i)` is a value $`v_i` of
type $`t_i`. The names are looked up from the first, and the first check
that fails makes the path stuck:

* "`%x` is not defined", when $`E` has no value for $`x_i`;
* "`%x` does not have the operand's type", when its type is not $`t_i`;
* "an op has a number of operands other than its op instance takes", when
  one list ends before the other.

So an op's semantics only ever sees values of the types that its signature
promises.
:::

:::readable Koan.Func.jump (pin := Koan.Func.block?) (pin := Koan.Succ) (pin := Koan.Env.value) (pin := Koan.Env.bind) (fingerprint := "10930279865611057687")
*Definition: jumping to a successor.* Let a terminator of the function
$`f` have the
{ref "The-koan-specification--Abstract-syntax--Modules___-functions___-blocks-and-ops"}[successors]
$`s_0, \dots, s_{m-1}`, and let its
{ref "The-koan-specification--Execution--Effects-and-op-semantics"}[rule]
say $`\mathsf{goto}~i`. In the environment $`E`, the jump finds where the run
goes on, by these steps; the first that fails makes the path stuck, with
the reason in brackets:

1. Take $`s_i` (there is no successor $`i` when $`i \geq m`). Its label is
   $`l` and the names of the values it passes are $`y_1, \dots, y_k`.
2. Take the block $`b = \mathrm{block}_f(l)` (no block of $`f` has the
   label $`l`).
3. Look up $`w_j = E(y_j)` for each $`j` (some $`y_j` is not defined).
4. Bind the names $`z_1, \dots, z_p` of the arguments of $`b` to
   $`w_1, \dots, w_k` (the counts differ).
5. Check that the types of $`w_1, \dots, w_k` are the types of the
   arguments of $`b` (they differ).

The run goes on at the ops of $`b`, in the environment
$`[z_1 \mapsto w_1, \dots, z_p \mapsto w_p] \cdot E`. Here
$`\mathrm{block}_f(l)` is the first block of $`f` with the label $`l`, as in
{ref "The-koan-specification--Validation--Scope-and-symbols"}[scope and symbols].
This is how block arguments take the values that a branch passes
(ADR-2026-10-29-2010), and a poison value arrives as poison.
:::

:::readable Koan.Module.func? Koan.Module.func?_none_of_calls (pin := Koan.Module.funcs) (pin := Koan.Module.Valid) (fingerprint := "14218005392102269192")
*Definition: the function with a symbol.* $`\mathrm{lookup}_M(s)` is the
first function of the module $`M`, in the order of its items, whose symbol
is $`s`, or none when there is no such function. A call of $`s` runs it.
Validation gives each function of a
{ref "The-koan-specification--Validation--The-general-rules"}[valid module]
its own symbol, so there the first is the only one.

*Theorem: a symbol with no function in one module has none in the
other.* Take modules $`M` and $`M'` such that, for each symbol $`s`,
either $`\mathrm{lookup}_{M'}(s) = \mathrm{lookup}_M(s)`, or both are
functions, related as some relation asks. Then when
$`\mathrm{lookup}_{M'}(s)` is none, so is $`\mathrm{lookup}_M(s)`. With
$`M` declaring each symbol that $`M'` declares, a call that goes to the
external-call rule in $`M'` then goes to it in $`M` too.
:::

:::readable Koan.Func.enter Koan.Func.enter_env Koan.Func.bindParams (pin := Koan.Func.blocks) (fingerprint := "4013439815750370075")
*Definition: entering a function.* $`\mathrm{enter}_f(w_1, \dots, w_n)`,
for typed values $`w_1, \dots, w_n` and a function $`f` with the
parameters $`(p_1 : t_1), \dots, (p_m : t_m)`, finds where a run of $`f`
starts, by these steps; the first that fails makes the path stuck:

1. Take the entry block $`e`, the first block of $`f` (the function has no
   blocks).
2. Check that $`e` declares no arguments (the entry block declares
   arguments).
3. Check that the types of $`w_1, \dots, w_n` are $`t_1, \dots, t_m`
   (a call passes arguments of other types).

The run starts at the ops of $`e`, in the environment
$`[p_1 \mapsto w_1, \dots, p_m \mapsto w_m]`, which holds the parameters
and nothing else.

A run of a function that starts binds each parameter to its argument: the
environment it starts in is the one that binding the parameters gives.

Binding the parameters of $`f` to $`w_1, \dots, w_n` is that environment,
$`[p_1 \mapsto w_1, \dots, p_m \mapsto w_m]`, whatever the types; a callee
receives it, with what it receives at the places of its signature in place
of $`w^*`.
:::

:::readable Koan.Module.callable (pin := Koan.Module.func?) (pin := Koan.Module.declares) (fingerprint := "11424224889121803848")
*Definition: the symbols a run can call.* For types $`t^*` and $`r^*`,
the module $`M` can call the symbol $`s` on arguments of the types $`t^*`
for results of the types $`r^*`, $`\mathrm{callable}_M(t^*, r^*)(s)`,
when $`s` names a function of $`M` whose parameter types are $`t^*` and
whose result types are $`r^*`, or, when $`s` names no function of $`M`,
when $`M`
{ref "The-koan-specification--Execution--The-external-call-rule"}[declares]
$`s` for those types. The run gives this test to the rule of an op whose
callee is picked when it runs (#48), so that the rule can be UB on a
symbol that names no function, or one of another signature, as the
human's ruling of 2026-11-19 on #48 asks.
:::

:::readable Koan.extMarkers Koan.Module.tailTyped Koan.Module.tailCallable Koan.Module.tailTyped_of_tailCallable (pin := Koan.Module.func?) (pin := Koan.markersAgree) (pin := Koan.DialectCall) (fingerprint := "7946685911885145796")
*Definitions: the symbols a tail call can call.* For types $`t^*` and
$`r^*`, $`\mathrm{tailTyped}_M(t^*, r^*)(s)` holds when $`s` names a
function of $`M` whose parameter types are $`t^*` and whose result types
are $`r^*`. Unlike $`\mathrm{callable}`, a declaration never qualifies: a
tail call's callee is a function of the module, whose frame takes its
caller's place (ADR-2026-11-09-1553). This is what a direct tail call's
run needs of its callee; validation checks its markers.

The extension markers of the places of a signature of the types $`t^*`
with the attributes $`A`, $`\mathrm{extMarkers}(t^*, A)`, are what the
dialect's $`\mathrm{extMarker?}` gives each place: for the core, its `sext`
or `zext`. With the attributes $`A` of the caller's results too, the
module $`M` can tail-call $`s`, $`\mathrm{tailCallable}_M(t^*, r^*, A)(s)`,
when $`\mathrm{tailTyped}_M(t^*, r^*)(s)` holds and the function $`g` that
$`s` names marks each result that $`A` marks, with the same marker:
$`\mathrm{markersAgree}(\mathrm{extMarkers}(r^*, A), \mathrm{extMarkers}(\mathrm{res}(g), \mathrm{resAttrs}(g)))`. The run
gives this test to the rule of a tail call whose callee is picked when it
runs, so a pick of a function whose markers disagree with the caller's is
UB: the human ruled so on 2026-12-09 (#248, option C). A symbol that
$`M` can tail-call is one of the types a tail call needs.
:::

:::readable Koan.Module.results_of_calls Koan.Module.tailCallable_of_calls (fingerprint := "4993394331355805339")
*Theorem: two modules agree on the results of their functions.* Take
modules $`M` and $`M'` such that, for each symbol $`s`, either
$`\mathrm{lookup}_{M'}(s) = \mathrm{lookup}_M(s)`, or both are functions
related as some relation asks, and let the relation keep result types. A
symbol that names a function $`g` of $`M` and a function $`g'` of $`M'`
then names functions of the same result types, so a tail call of it is
stuck in one module exactly when it is stuck in the other.

*Theorem: the target can tail-call what the source can.* When the relation
keeps parameter types, result types and result attributes too, $`M'` can
tail-call each symbol that $`M` can tail-call, for the same types and
attributes: a rule that picks a tail call's
callee in both modules is given tests that agree on the symbols it picks
in the source.
:::
