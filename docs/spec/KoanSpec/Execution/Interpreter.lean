import VersoManual
import Koan.Execution.Interpreter
import Koan.Validation.Rules
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the interpreter, which renders
`Koan.Execution.Interpreter` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "The interpreter: readable blocks" =>

:::moduleDocs (fingerprint := "13493929353698611378")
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

:::readable Koan.Env Koan.stuck Koan.Env.value Koan.Env.bind (pin := Koan.Stuck) (pin := Koan.DVal) (pin := Koan.Func.Valid) (fingerprint := "6565639302421463085")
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

:::readable Koan.Func.enter (pin := Koan.Func.blocks) (fingerprint := "11898189493370259061")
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

:::readable Koan.Func.runOps (pin := Koan.Module.callable) (pin := Koan.Result) (pin := Koan.Exit) (pin := Koan.Stuck) (pin := Koan.Env.operands) (pin := Koan.Env.bind) (pin := Koan.Func.jump) (pin := Koan.Module.func?) (pin := Koan.Func.enter) (pin := Koan.Module.declares) (pin := Koan.DialectExtCall) (fingerprint := "8493915115653566178")
*Definition: running the ops of a block.* For every dialect, for every way
of computing in which the dialect's ops have their
{ref "The-koan-specification--Execution--Effects-and-op-semantics"}[semantics],
$`\mathrm{run}_M(n, f, E, o^*)` runs the ops $`o^*` of a block of the
function $`f` of the module $`M`, then the blocks that control goes to, in
the environment $`E`, with $`n` steps of fuel. It ends in one of four ways:
it returns typed values with some steps of fuel left; it runs out of
{ref "The-koan-specification--Execution--Fuel-and-progress"}[fuel]; it is
stuck; or an op's semantics ends it, for example with immediate UB.

With no fuel, $`\mathrm{run}_M(0, f, E, o^*)` runs out of fuel. With
$`n + 1` steps, a block with no ops left is stuck ("a block ends without a
terminator"). Otherwise the run takes the first op $`o` of $`o^*`, leaves
the rest $`o'^*`, takes one step of fuel, and goes on by these steps; a
check that fails makes the path stuck:

1. Check that $`o` owns no region of the core's kind; no rule runs one.
   The interpreter does not enter a region of a dialect's kind: an op that
   owns one runs by its dialect's semantics, as any other op does.
2. Take $`v^*`, the values of the operands of $`o` in $`E`, for the
   operand types of $`o`.
3. When $`o` is a terminator, check that $`o'^*` is empty, then run
   $`\mathrm{exit}_o(v^*)`:
   * on $`\mathsf{ret}`, check that the operand types of $`o` are the
     result types of $`f`, and return $`v^*`, each value with its type,
     with $`n` steps left;
   * on $`\mathsf{goto}~i`, jump to the successor $`i` of $`o`, and run the
     ops of the block it names, in the environment the jump gives, with
     $`n` steps.
4. When $`o` is not a terminator and $`\mathrm{callee}(o)` is none, run
   $`\mathrm{denote}_o(v^*)`, bind the names of the results of $`o` to the
   values it gives (their counts must agree), and run $`o'^*` with $`n`
   steps.
5. When $`o` is not a terminator, $`\mathrm{callee}(o)` is
   $`\mathsf{fixed}~s` and $`g = \mathrm{lookup}_M(s)` is a function, enter
   $`g` with $`v^*`, and run its entry block with $`n` steps, in a frame of
   its own:
   * when the callee runs out of fuel, so does the caller;
   * when it returns typed values with $`k` steps left, check that their
     types are the result types of $`o`, bind the names of the results of
     $`o` to them (their counts must agree), and run $`o'^*` with
     $`\min(k, n)` steps.
6. When $`o` is not a terminator, $`\mathrm{callee}(o)` is
   $`\mathsf{fixed}~s` and no function of $`M` has the symbol $`s`, check
   that $`M`
   {ref "The-koan-specification--Execution--The-external-call-rule"}[declares]
   $`s` for the operand types and the result types of $`o`, then run the
   declaration’s interaction. An atomic call runs the dialect’s external
   rule on typed arguments. An interactive call can request a function of
   this module, run it in its own frame and receive its result before giving
   the declaration’s final values. An exhausted body exhausts the caller.
   Check the returned types against the results of $`o` and bind the names
   of its results to those values. Continue with the remaining budget of
   the interaction, bounded by $`n`.
7. When $`o` is not a terminator and $`\mathrm{callee}(o)` is
   $`\mathsf{picked}`, run its rule
   $`\mathrm{pick}_o(\mathrm{callable}_M(t^*, \mathrm{ret}(o)), v^*)`, where
   $`t^*` is the operand types of $`o` but the first. On a symbol $`s`,
   with no step left, $`n = 0`, run out of fuel; with $`n = n' + 1`, call
   $`s` on $`v^*` but its first value, as steps 5 and 6 call a fixed
   symbol, with $`n'` steps, for the types $`t^*` (#48, the human's ruling
   of 2026-11-19). The rule takes the op's step, as an op that runs by its
   own rule does, and the call one more.

Here $`\mathrm{exit}_o`, $`\mathrm{denote}_o`, $`\mathrm{pick}_o`,
$`\mathrm{callee}(o)` and $`\mathrm{ext}` are what the dialect says of $`o` and of external calls;
looking operands up, jumping, looking a
symbol up and entering a function are the blocks above. Running in a frame
is the way of computing's
{ref "The-koan-specification--Execution--The-frame-effect"}[frame effect]:
with memory, it frees the callee's stack allocations when the callee
returns (ADR-2026-11-09-1548); with no memory, it changes nothing. Each op takes one
step, the terminator and the call included, an op whose callee is picked
two, its rule's and its call's, and a callee runs on the steps
its caller has left, so a caller and all its callees share one budget
(ADR-2026-10-29-2009). A run gives back at most the steps it was given, as
{ref "The-koan-specification--Execution--The-runs-of-a-function___-and-fuel-monotonicity"}[the runs of a function]
shows, so $`\min(k, n)` is $`k`; the minimum makes it plain that the
budget shrinks at every step, so that every run ends, however deep its
calls go. When the callee is stuck or ends with UB, so does the caller;
when the external-call rule ends with UB, so does the caller; when the
rule that picks a callee ends with UB, so does the run.
:::

:::readable Koan.Func.run (pin := Koan.Run) (pin := Koan.Func.enter) (pin := Koan.Func.runOps) (fingerprint := "5147855758328904522")
*Definition: the run of a function.* For a function $`f` of the module
$`M`, values $`v^*` of its parameter types and $`\mathit{fuel}` steps of
fuel, the run enters $`f` with $`v^*`, and runs its entry block with
$`\mathit{fuel}` steps, in a frame of its own, as a callee runs. A return gives the values returned, each with its
type, and drops the steps left, which matter only to a caller. The installed
interaction applies to declarations in this function and in its callees. Running
out of fuel stays so, and a path that is stuck or ends with UB stays so.

In the
{ref "The-koan-specification--Execution--Outcomes-and-behaviours"}[set monad],
this run is a run in the sense of the outcomes: the set of the ways it
may end, each with the list of values returned, out of fuel, with UB or
stuck.
:::
