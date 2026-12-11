import VersoManual
import Koan.Execution.StepPath
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on a run of ops, one step at a time, which renders
`Koan.Execution.StepPath` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "A run of ops, one step at a time: readable blocks" =>

:::moduleDocs (fingerprint := "18154059839629304992")
:::

:::readable Koan.Func.StepPath (pin := Koan.Func.runOps) (pin := Koan.Func.TailsAt) (pin := Koan.Func.CallsAt) (fingerprint := "13943067870289619798")
*Definition: the fourteen ways a step goes on.* Write
$`\mathrm{run}_M(n, f, E, o^*)` for the
{ref "The-koan-specification--Execution--The-interpreter"}[run of the ops]
$`o^*` of the function $`f` of the module $`M`, in the environment $`E`,
with $`n` steps of fuel, and $`e \in \mathrm{run}_M(n, f, E, o^*)` when
one of its paths ends with $`e`. A run of ops that returns gives typed
values $`u^*` and the steps $`k` it leaves: $`\mathsf{ret}~(u^*, k)`.

Take a run $`\mathrm{run}_M(n + 1, f, E, o\,o'^*)` whose first op is $`o`.
In each of the fourteen ways, $`o` owns no region of the core's kind, and
the values $`v^*` of its operands are found in $`E`, of its operand types.
When $`o` is a terminator with no callee and $`o'^*` is empty, its exit
$`\mathrm{exit}_o(v^*)` may end:

1. with $`\mathsf{ub}~r`, and the path ends with $`\mathsf{ub}~r`;
2. with a return, the operand types of $`o` are the result types of $`f`,
   and the path ends with $`\mathsf{ret}~(v^*, n)`;
3. with a jump to the successor $`i`, which goes to the block $`b` in the
   environment $`E_1`, and the path ends with an end $`e` of
   $`\mathrm{run}_M(n, f, E_1, \mathrm{body}(b))`.

When $`o` is a terminator with a callee and $`o'^*` is empty, a proper
tail call (ADR-2026-11-09-1553):

4. it {ref "The-koan-specification--Execution--The-callee-of-a-tail-call"}[tail-calls]
   a symbol $`s` on arguments $`a^*` with $`n'` steps for the callee,
   $`g = \mathrm{lookup}_M(s)` is a function with the result types of
   $`f`, entering it, $`\mathrm{enter}_g(a^*)`, starts at the ops $`p^*`,
   and the path ends with an end $`e` of the tail call's hop on $`a^*`: in
   the frame that replaces $`f`'s, each value of $`a^*` goes through its
   parameter's place, and $`p^*` runs with $`n'` steps on what $`g`
   receives. What the callee returns, $`f` returns;
5. its callee is picked, and its rule
   $`\mathrm{pick}_o(\mathrm{tailCallable}_M(\ldots), v^*)` ends with
   $`\mathsf{ub}~r`, and so does the path;
6. its callee is picked, its rule ends with a symbol, and $`n = 0`: no
   step is left for the call, and the path ends with
   $`\mathsf{fuel\_exhausted}`.

When $`o` is not a terminator and has no callee, its semantics
$`\mathrm{denote}_o(v^*)` may end:

7. with $`\mathsf{ub}~r`, and the path ends with $`\mathsf{ub}~r`;
8. with results $`w^*`, as many as the names $`x^*` of the results of
   $`o`, and the path ends with an end $`e` of
   $`\mathrm{run}_M(n, f, [x^* \mapsto w^*] \cdot E, o'^*)`.

When $`o` is not a terminator, it
{ref "The-koan-specification--Execution--The-callee-of-a-call"}[calls]
a symbol $`s` on arguments $`a^*`, with $`n'` steps for the call. When the
module has the function $`g = \mathrm{lookup}_M(s)`, entering it,
$`\mathrm{enter}_g(a^*)`, starts at the ops $`p^*` in the environment
$`G`, and its run $`\mathrm{run}_M(n', g, G, p^*)` may end:

9. with $`\mathsf{ub}~r`, and the path ends with $`\mathsf{ub}~r`;
10. with $`\mathsf{fuel\_exhausted}`, and the path ends so;
11. with $`\mathsf{ret}~(u^*, k)`, the types of $`u^*` are the result types
    of $`o`, the values $`u^*` are as many as the names $`x^*` of the
    results of $`o`, and the path ends with an end $`e` of
    $`\mathrm{run}_M(\min(k, n'), f, [x^* \mapsto u^*] \cdot E, o'^*)`.

When no function of the module has the symbol $`s`, and the module
{ref "The-koan-specification--Execution--The-external-call-rule"}[declares]
$`s` for the types of $`a^*` and the result types of $`o`:

12. the external-call rule, UB in the set monad, ends the path with
    $`\mathsf{ub}`, for the reason that an external call has no meaning
    without a world.

When $`o` is not a terminator and its callee is picked, its rule may also
end:

13. with $`\mathsf{ub}~r`, and the path ends with $`\mathsf{ub}~r`;
14. with a symbol, when $`n = 0`: no step is left for the call, and the
    path ends with $`\mathsf{fuel\_exhausted}`.

Here $`[x^* \mapsto w^*] \cdot E` binds each name to its value in front
of $`E`, and $`\mathrm{lookup}_M`, $`\mathrm{exit}_o`,
$`\mathrm{denote}_o` and $`\mathrm{enter}_g` are as in the
{ref "The-koan-specification--Execution--The-interpreter"}[interpreter],
which also says why a caller goes on with $`\min(k, n')` steps: a run
leaves at most the steps it was given, so this is $`k`.
:::
