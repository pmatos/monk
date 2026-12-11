import VersoManual
import Koan.Execution.Calls
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on progress with calls, which renders
`Koan.Execution.Calls` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Progress with calls: readable blocks" =>

:::moduleDocs (fingerprint := "2435701212389472674")
:::

:::readable Koan.Func.InModule (fingerprint := "322763345733317534")
*Definition: a function that runs within a module.* The ops of a function
$`f` _run within the module $`M`_ when, for every op $`o` of every block
of $`f`:

* if $`o` is not a terminator and calls the symbol $`s`,
  $`\mathrm{callee}(o) = s`, then the module can call that symbol on the operand types and for the result types of the op;
* if $`o` is not a terminator and its callee is picked, every symbol $`s`
  that $`\mathrm{pick}_o` may give, on any operands, is one the run can
  call: the module has a function, or an external declaration, with the
  symbol $`s` that takes the operands of $`o` but the first and gives its
  results;
* if $`o` is a terminator that calls the symbol $`s`, a proper tail call
  (ADR-2026-11-09-1553), $`\mathrm{tailTyped}_M` holds of $`s` for the
  operand types of the op: the module has a function with the symbol $`s`
  that takes them and gives the result types of $`f`, whose markers
  validation checks;
* if $`o` is a terminator and its callee is picked, every symbol that
  $`\mathrm{pick}_o` may give, on any operands, is one the module can
  tail-call on the operands of $`o` but the first, from $`f`'s result
  types and attributes, so its markers agree with $`f`'s;
* if $`o` is a terminator, whenever $`\mathrm{exit}_o` may end with
  $`\mathsf{goto}~i`, on any operands, $`i < \mathrm{nsucc}(o)`, and $`o`
  has no result types;
* if $`o` is a terminator, whenever $`\mathrm{exit}_o` may end with
  $`\mathsf{ret}`, on any operands, its operand types are the result types
  of $`f`.

$`\mathrm{sig}(o)` and $`\mathrm{ret}(o)` are the operand and result types
of the op instance of $`o`, $`\mathrm{nsucc}(o)` its number of successors,
and $`\mathrm{callee}(o)` and $`\mathrm{exit}_o`, run in the set monad,
what the dialect
{ref "The-koan-specification--Execution--Effects-and-op-semantics"}[says of the op].
The two rules for terminators are those of a function that
{ref "The-koan-specification--Execution--Progress-with-jumps-and-loops"}[runs within itself].
The first is what a call needs: its symbol names a definition or declaration
accepting the call in the enclosing table. A dialect's own
validation rule for a call must ask it, as the
{ref "The-koan-specification--Validation--Core-rules"}[core rule] for
$`\mathsf{call}` does. Here, as in every block of this section, the
dialect is one that the interpreter can run in the set monad, as for
{ref "The-koan-specification--Execution--The-runs-of-a-function___-and-fuel-monotonicity"}[the runs of a function].
:::

:::readable Koan.Func.Local.inModule (pin := Koan.Func.Local) (fingerprint := "9363933617520968081")
*Theorem: a function that runs within itself runs within every module.*
For every module $`M`, a function that runs within itself runs within
$`M`: it calls no function, so the rules for calls hold of none of its
ops, and its terminators keep to the same two rules.
:::

:::readable Koan.Module.calls_noStuck Koan.Module.tail_noStuck (pin := Koan.NoStuck) (fingerprint := "17917204247586708108")
*Theorem: in a module whose functions are all valid and run within it,
the run from any op of any of its functions has no stuck path.* Let every
function of the module $`M` be valid in a module context $`C` and run
within $`M`. Take any budget $`n`, function $`f` of $`M`, block $`b` of
$`\mathrm{blocks}(f)`, index $`i` less than the number of ops of $`b`,
and environment $`E` that
{ref "The-koan-specification--Execution--Scope-along-a-run"}[holds every value in scope]
at the op at index $`i` of $`b`. Let $`o^*` be the ops of $`b` from index
$`i` on. Then $`\mathrm{run}_M(n, f, E, o^*)` has no stuck path: it may
not end stuck.

Here $`\mathrm{run}_M(n, f, E, o^*)` is the
{ref "The-koan-specification--Execution--The-interpreter"}[interpreter]'s
run of the ops $`o^*` of $`f`, in the set monad, in the environment
$`E`, with $`n` steps of fuel; a call to a definition runs its body with the steps the caller has left. A call to a declaration ends in the external-call UB of this world-free layer.

The proof is by induction on $`n`, for every function of $`M` at once,
calls, recursion and mutual recursion included. A call is the one step
that the section on jumps does not take, and the section on
{ref "The-koan-specification--Execution--What-a-call-step-needs"}[what a call step needs]
gives its parts: the callee is found and starts, holding every value in
scope; it runs with fewer steps than the caller had, so the induction
covers it, however deep the calls go; it returns values of the call's
result types, which bind; and the caller goes on with the steps the
callee leaves, fewer again. An op whose callee is picked first runs its
rule, which ends with UB or a symbol the run can call; with no step left,
the path runs out of fuel there, and otherwise the call goes on as a call
of that symbol. A callee that ends with UB or out of fuel ends its caller
so, and that is not stuck.
A proper tail call (ADR-2026-11-09-1553) runs its callee, a function of
the module whose results are its caller's, in its caller's place, with
$`n` steps for the callee, on what the places of its parameters give it:
it has no stuck path when no run of a function of the module with at most
$`n` steps is stuck from the entry of its body, on any values of its
parameter types.
:::

:::readable Koan.Func.neverStuck_of_inModule (pin := Koan.NeverStuck) (fingerprint := "8311450533090213077")
*Theorem: every function of a module whose functions are all valid and
run within it has no stuck path, calls and recursion included.* Let every
function of the module $`M` be valid in a module context $`C` and run
within $`M`. For every function $`f` of $`M` and every vector $`v^*` of
values of its parameter types, $`\mathrm{runs}_M(f)(v^*)` has
{ref "The-koan-specification--Execution--Fuel-and-progress"}[no stuck path]:
at every budget $`n`, no path of $`\mathrm{runs}_M(f)(v^*)_n` is stuck.

Here $`\mathrm{runs}_M(f)(v^*)_n` is the
{ref "The-koan-specification--Execution--The-runs-of-a-function___-and-fuel-monotonicity"}[run of f]
on $`v^*` with $`n` steps of fuel. A run may call any function of $`M`,
itself included, as deep as its fuel allows.
:::
