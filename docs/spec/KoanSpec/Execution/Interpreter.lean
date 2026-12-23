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

:::moduleDocs (fingerprint := "331062934556258036")
:::

:::readable Koan.Func.runOps Koan.Func.tailOps Koan.Func.callOps (pin := Koan.Module.callable) (pin := Koan.Module.tailCallable) (pin := Koan.Result) (pin := Koan.Exit) (pin := Koan.Stuck) (pin := Koan.Env.operands) (pin := Koan.Env.bind) (pin := Koan.Func.jump) (pin := Koan.Module.func?) (pin := Koan.Func.enter) (pin := Koan.Func.callWith) (pin := Koan.Module.declares) (pin := Koan.DialectExtCall) (fingerprint := "3817654405669439308")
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
3. When $`o` is a terminator and $`\mathrm{callee}(o)` is none, check
   that $`o'^*` is empty, then run $`\mathrm{exit}_o(v^*)`:
   * on $`\mathsf{ret}`, check that the operand types of $`o` are the
     result types of $`f`, and return $`v^*`, each value with its type,
     with $`n` steps left;
   * on $`\mathsf{goto}~i`, jump to the successor $`i` of $`o`, and run the
     ops of the block it names, in the environment the jump gives, with
     $`n` steps.
4. When $`o` is a terminator with a callee, a proper tail call
   (ADR-2026-11-09-1553), check that $`o'^*` is empty. When
   $`\mathrm{callee}(o)` is $`\mathsf{fixed}~s`, check that
   $`g = \mathrm{lookup}_M(s)` is a function, which a declaration is not,
   and that its result types are those of $`f`; enter $`g` with
   $`v^*`, and run its entry block with $`n` steps in $`f`'s place: leave
   $`f`'s frame and enter one for $`g`, by the tail form of the frame
   effect, give each value of $`v^*` to $`g` through
   {ref "The-koan-specification--Execution--Where-a-call-starts-its-callee"}[its parameter's place],
   and run the block on what $`g` receives. What $`g` returns, $`f`
   returns: the call that began the chain of tail calls makes the result
   slots and gives the results. When $`\mathrm{callee}(o)` is
   $`\mathsf{picked}`, run its rule
   $`\mathrm{pick}_o(\mathrm{tailCallable}_M(t^*, \mathrm{res}(f), \mathrm{resAttrs}(f)), v^*)`,
   where $`t^*` is the operand types of $`o` but the first and
   $`\mathrm{resAttrs}(f)` the attributes of $`f`'s results, so that a
   pick of a function that does not mark them as $`f` does is UB; on a symbol
   $`s`, with no step left, run out of fuel, and with $`n = n' + 1`,
   tail-call $`s` on $`v^*` but its first value, as for a fixed symbol,
   with $`n'` steps.
5. When $`o` is not a terminator and $`\mathrm{callee}(o)` is none, run
   $`\mathrm{denote}_o(v^*)`, bind the names of the results of $`o` to the
   values it gives (their counts must agree), and run $`o'^*` with $`n`
   steps.
6. When $`o` is not a terminator, $`\mathrm{callee}(o)` is
   $`\mathsf{fixed}~s` and $`g = \mathrm{lookup}_M(s)` is a function,
   {ref "The-koan-specification--Execution--Where-a-call-starts-its-callee"}[call] $`g` with $`v^*`, running
   its entry block with $`n` steps:
   * when the callee runs out of fuel, so does the caller;
   * when it returns typed values with $`k` steps left, check that their
     types are the result types of $`o`, bind the names of the results of
     $`o` to them (their counts must agree), and run $`o'^*` with
     $`\min(k, n)` steps.
7. When $`o` is not a terminator, $`\mathrm{callee}(o)` is
   $`\mathsf{fixed}~s` and no function of $`M` has the symbol $`s`, check
   that $`M`
   {ref "The-koan-specification--Execution--The-external-call-rule"}[declares]
   $`s` for the operand types and the result types of $`o`, then run the
   declaration’s interaction. An atomic call runs the dialect’s external
   rule on typed arguments. An interactive call can request a function of
   this module, run it in its own frame and receive its result before giving
   the declaration’s final values; it frames the call when the declaration
   at the call, with the arguments $`o` marks ($`\mathrm{siteAttrs}(o)`),
   is marked. An exhausted body exhausts the caller.
   Check the returned types against the results of $`o` and bind the names
   of its results to those values. Continue with the remaining budget of
   the interaction, bounded by $`n`.
8. When $`o` is not a terminator and $`\mathrm{callee}(o)` is
   $`\mathsf{picked}`, run its rule
   $`\mathrm{pick}_o(\mathrm{callable}_M(t^*, \mathrm{ret}(o)), v^*)`, where
   $`t^*` is the operand types of $`o` but the first. On a symbol $`s`,
   with no step left, $`n = 0`, run out of fuel; with $`n = n' + 1`, call
   $`s` on $`v^*` but its first value, as steps 6 and 7 call a fixed
   symbol, with $`n'` steps, for the types $`t^*` (#48, the human's ruling
   of 2026-11-19). The rule takes the op's step, as an op that runs by its
   own rule does, and the call one more.

Here $`\mathrm{exit}_o`, $`\mathrm{denote}_o`, $`\mathrm{pick}_o`,
$`\mathrm{callee}(o)` and $`\mathrm{ext}` are what the dialect says of $`o` and of external calls;
looking operands up, jumping, looking a
symbol up and entering a function are the
{ref "The-koan-specification--Execution--The-parts-of-a-run"}[parts of a run]. Running in a frame
is the way of computing's
{ref "The-koan-specification--Execution--The-frame-effect"}[frame effect]:
with memory, it frees the callee's stack allocations when the callee
returns (ADR-2026-11-09-1548); with no memory, it changes nothing. A tail
call leaves its caller's frame before its callee runs, so the depth of the
frames stays that of its caller (ADR-2026-11-09-1553). Each op takes one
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

What a call of $`g` on $`w^*` does once $`g` is entered at the ops $`o^*`
of its entry block, with its body run as
$`\mathrm{run}_M(n, g, \cdot, o^*)`, is written
$`\mathrm{callOps}_M(n, g, w^*, o^*)`: the places of its signature around
that run
({ref "The-koan-specification--Execution--Where-a-call-starts-its-callee"}[where a call starts its callee]).
A tail call's callee starts through `Func.tailBody` (`Func.tailOps`): its
arguments go through their places in the frame that replaces its caller's,
and its body runs.
:::

:::readable Koan.Func.run (pin := Koan.Run) (pin := Koan.Func.callWith) (pin := Koan.Func.runOps) (fingerprint := "11841846935846014010")
*Definition: the run of a function.* For a function $`f` of the module
$`M`, values $`v^*` of its parameter types and $`\mathit{fuel}` steps of
fuel, the run {ref "The-koan-specification--Execution--Where-a-call-starts-its-callee"}[calls]
$`f` with $`v^*`, running its entry block with $`\mathit{fuel}` steps, as a
callee runs. A return gives the values returned, each with its
type, and drops the steps left, which matter only to a caller. The installed
interaction applies to declarations in this function and in its callees. Running
out of fuel stays so, and a path that is stuck or ends with UB stays so.

In the
{ref "The-koan-specification--Execution--Outcomes-and-behaviours"}[set monad],
this run is a run in the sense of the outcomes: the set of the ways it
may end, each with the list of values returned, out of fuel, with UB or
stuck.
:::
