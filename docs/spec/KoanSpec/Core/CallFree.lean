import VersoManual
import Koan.Core.CallFree
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on core functions without calls, which
renders `Koan.Core.CallFree` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Core functions without calls: readable blocks" =>

:::moduleDocs (fingerprint := "10708609686864336987")
:::

:::readable Koan.Core.Op.isCall Koan.Core.CallFree (fingerprint := "3775188088026766348")
A direct call names its callee. An indirect call obtains its callee from the first operand.
A tail call of either form counts as a call too.
A function is without calls precisely when none of the operations in its blocks has either form.
Checking each operation decides this property.
:::

:::readable Koan.Core.Op.total (pin := Koan.OpTotal) (fingerprint := "4114201162147432753")
*Theorem: every core op but an indirect call, $`\mathsf{call}`, $`\mathsf{alloca}`,
the loads and stores, $`\mathsf{fieldaddr}`, $`\mathsf{globaladdr}`, $`\mathsf{funcaddr}`, the
copies and moves, the fills, $`\mathsf{ptr\_expose}` and
$`\mathsf{ptr\_from\_int}` is total in the set monad.* Every core op that is not a call, touches no
memory and reads no item of the run is
{ref "The-koan-specification--Execution--Poison-classes"}[total]: on every
operand vector, its semantics, or its exit for a terminator, has some
outcome. Each op's family proves it in its obligations, from
$`\mathsf{const}` to $`\mathsf{ret}`. $`\mathsf{call}` is left out: a run
never uses its semantics, and goes on by its callee's run
(ADR-2026-10-29-2006). $`\mathsf{alloca}`, the loads and stores,
$`\mathsf{fieldaddr}`, $`\mathsf{globaladdr}`, $`\mathsf{funcaddr}`, the copies and moves, the
fills, $`\mathsf{ptr\_expose}` and $`\mathsf{ptr\_from\_int}` are left out
too: they have
no rule in the set monad, and are total with memory by their own rules
({ref "The-koan-specification--Memory--Stack-allocation-obligations"}[stack allocation obligations],
{ref "The-koan-specification--Memory--Load-obligations"}[load obligations],
{ref "The-koan-specification--Memory--Store-obligations"}[store obligations],
{ref "The-koan-specification--Memory--Field-address-obligations"}[field address obligations],
{ref "The-koan-specification--Memory--Global-address-obligations"}[global address obligations],
{ref "The-koan-specification--Memory--Copy-and-move-obligations"}[copy and move obligations],
{ref "The-koan-specification--Memory--Fill-obligations"}[fill obligations],
{ref "The-koan-specification--Memory--Pointers-as-integers-obligations"}[pointers as integers obligations]).
:::

:::readable Koan.Core.Op.exit_goto (pin := Koan.Core.Op.exit?) (pin := Koan.Core.brExit) (pin := Koan.Core.condBrExit) (pin := Koan.Core.Op.returnTypes) (pin := Koan.Core.retExit) (pin := Koan.Core.unreachableExit) (fingerprint := "11541996038180791027")
*Theorem: a core terminator that jumps goes to a successor that it has,
and gives no results.* For every core op $`o` that is a terminator, every
operand vector $`v^*` and every $`i`: if $`\mathrm{exit}_o(v^*)`, run in
the set monad, may end with $`\mathsf{goto}~i`, then
$`i < \mathrm{nsucc}(o)` and $`o` has no result types. Only
$`\mathsf{br}` and $`\mathsf{cond\_br}` jump, each to one of its
successors, and neither has results. $`\mathsf{ret}` returns,
$`\mathsf{unreachable}` is UB, and a tail call has no exit of its own: the
interpreter runs its callee instead.
:::

:::readable Koan.Core.Op.exit_ret (pin := Koan.Core.Op.exit?) (pin := Koan.Core.brExit) (pin := Koan.Core.condBrExit) (pin := Koan.Core.unreachableExit) (fingerprint := "8541352229239720316")
*Theorem: the only core op whose exit returns is $`\mathsf{ret}`.* For
every core op $`o` and operand vector $`v^*`: if $`\mathrm{exit}_o(v^*)`,
run in the set monad, may end with $`\mathsf{ret}`, then $`o` is
$`\mathsf{ret}~t^*` for some types $`t^*`. $`\mathsf{br}` always jumps,
$`\mathsf{cond\_br}` jumps, or hits UB on a poison condition, and
$`\mathsf{unreachable}` always hits UB.
:::

:::readable Koan.Core.Op.callee_none (pin := Koan.Core.Op.callTarget?) (fingerprint := "16754075229189607643")
*Theorem: a core op other than $`\mathsf{call}` calls no function.* For
every core op $`o` that is not a call, $`\mathrm{callee}(o)` is none: in
the core dialect, only $`\mathsf{call}` calls a function.
:::

:::readable Koan.Core.local_of_valid (pin := Koan.Func.Local) (pin := Koan.Core.Op.Valid) (pin := Koan.Core.Op.sig) (fingerprint := "1258765860324409622")
*Theorem: every valid core function without calls runs within itself.*
Let $`f` be a core function that is
{ref "The-koan-specification--Validation--The-general-rules"}[valid] in a
module context and without calls. Then $`f`
{ref "The-koan-specification--Execution--Progress-with-jumps-and-loops"}[runs within itself]:

* none of its ops calls a function, by the previous theorem;
* $`\mathsf{br}` and $`\mathsf{cond\_br}` go only to successors they have,
  and give no results;
* $`\mathsf{ret}~t^*`, the only op whose exit returns, takes operands of
  the types $`t^*`, which the
  {ref "The-koan-specification--Validation--Core-rules"}[core rule] of
  $`\mathsf{ret}` asks to be the result types of $`f`.
:::
