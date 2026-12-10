import VersoManual
import Koan.Core.ValidRuns
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on core functions with calls, which
renders `Koan.Core.ValidRuns` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Core functions with calls: readable blocks" =>

:::moduleDocs (fingerprint := "3074694966333971245")
:::

:::readable Koan.Core.Op.eq_call_of_callee (pin := Koan.Core.Op.callTarget?) (fingerprint := "15824302009438157032")
*Theorem: a core op that calls a function is $`\mathsf{call}` or
$`\mathsf{tail\_call}` of that function.* For every core op $`o` and
symbol $`g`: if $`\mathrm{callee}(o) = \mathsf{fixed}~g`, then $`o` is
$`\mathsf{call}~g : t^* \to r^*` for some types $`t^*` and $`r^*`, or
$`\mathsf{tail\_call}~g : t^*` for some types $`t^*`. So the rules that
validation makes of the two apply to every op of the core dialect that
names the function it calls.
:::

:::readable Koan.Core.Op.total_all (pin := Koan.OpTotal) (fingerprint := "16058864849235028019")
*Theorem: every core op with no callee that
touches no memory and reads no item is total in the set monad.* For every
core op $`o` that touches no memory, reads no item of the run, and for
which $`\mathrm{callee}(o)` is none, $`o` is
{ref "The-koan-specification--Execution--Poison-classes"}[total]: on every
operand vector, its semantics, or its exit for a terminator, has some
outcome. These are the core ops other than the calls and tail calls,
$`\mathsf{alloca}`, the loads and stores, $`\mathsf{fieldaddr}`,
$`\mathsf{globaladdr}`, $`\mathsf{funcaddr}`, the copies and moves, the fills,
$`\mathsf{ptr\_expose}` and $`\mathsf{ptr\_from\_int}`, each total by the
{ref "The-koan-specification--Execution--Core-functions-without-calls"}[previous section].
With $`\mathsf{alloca}`, the loads and stores, $`\mathsf{fieldaddr}`,
$`\mathsf{globaladdr}`, $`\mathsf{funcaddr}`, the copies and moves, the fills,
$`\mathsf{ptr\_expose}` and $`\mathsf{ptr\_from\_int}`, which are total
with memory by their own rules
({ref "The-koan-specification--Memory--Stack-allocation-obligations"}[stack allocation obligations],
{ref "The-koan-specification--Memory--Load-obligations"}[load obligations],
{ref "The-koan-specification--Memory--Store-obligations"}[store obligations],
{ref "The-koan-specification--Memory--Field-address-obligations"}[field address obligations],
{ref "The-koan-specification--Memory--Global-address-obligations"}[global address obligations],
{ref "The-koan-specification--Memory--Copy-and-move-obligations"}[copy and move obligations],
{ref "The-koan-specification--Memory--Fill-obligations"}[fill obligations],
{ref "The-koan-specification--Memory--Pointers-as-integers-obligations"}[pointers as integers obligations]),
they are the ops that the progress theorem for modules asks to be total,
the ops that the interpreter runs by their own rule.
:::

:::readable Koan.Core.inModule_of_valid (pin := Koan.Func.InModule) (pin := Koan.Core.Op.Valid) (pin := Koan.Core.Op.sig) (pin := Koan.Core.Op.returnTypes) (pin := Koan.Module.context) (fingerprint := "5704654676137946831")
*Theorem: every core function valid in the context of a module runs
within that module.* Let $`M` be a core module, and $`f` a core function
{ref "The-koan-specification--Validation--The-general-rules"}[valid] in the
context $`\mathrm{ctx}(M)` of $`M`, its symbol table, the references of
its location table and the layouts of its own table. Then $`f`
{ref "The-koan-specification--Execution--Progress-with-calls"}[runs within]
$`M`:

* each op of $`f` that names the function it calls is
  $`\mathsf{call}~g : t^* \to r^*` or $`\mathsf{tail\_call}~g : t^*`, and the
  {ref "The-koan-specification--Validation--Core-rules"}[core rule] of
  $`\mathsf{call}` requires a definition or declaration in the enclosing table accepting the operand and result types;
* $`\mathsf{br}` and $`\mathsf{cond\_br}` go only to successors they have,
  and give no results;
* $`\mathsf{ret}~t^*`, the only op whose exit returns, takes operands of
  the types $`t^*`, which the core rule of $`\mathsf{ret}` asks to be the
  result types of $`f`;
* $`\mathsf{unreachable}` neither jumps nor returns: its exit is UB, which
  ends the run;
* an indirect call checks the resolved name against its signature before entering the callee;
* the core rule of $`\mathsf{tail\_call}~g : t^*` requires a function of
  the module that takes $`t^*` and returns the result types of $`f`, so a
  named tail call meets the tail-call requirements of running within
  $`M`; an indirect tail call admits only such a function, which also
  marks each result that $`f` marks, when it picks.
:::
