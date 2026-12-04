import VersoManual
import Koan.Core.ControlLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on control-flow obligations, which
renders `Koan.Core.ControlLaws` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Control-flow obligations: readable blocks" =>

:::moduleDocs (fingerprint := "18253200975317819593")
:::

:::readable Koan.Core.ret_total Koan.Core.ret_monotone (pin := Koan.OpTotal) (pin := Koan.OpMonotone) (pin := Koan.Core.retExit) (pin := Koan.Core.Op.exit?) (pin := Koan.instDialectDenoteCoreDialectSetM) (fingerprint := "11110989503954287855")
*Theorem: $`\mathsf{ret}` is total and monotone.* For every list of
result types $`t^*`, under koan's execution rules, $`\mathsf{ret}~t^*` is
{ref "The-koan-specification--Execution--Poison-classes"}[total] and
{ref "The-koan-specification--Execution--Poison-classes"}[monotone].

$`\mathsf{ret}` is a terminator, so both obligations look at its exit,
where it sends control. By its
{ref "The-koan-specification--Execution--Control-flow-rules"}[rule], it
sends control back to the caller on every operand vector, poison or not:

$$`\mathrm{exit}_{\mathsf{ret}~t^*}(\vec{v}) = \{ \mathsf{ok}~\mathsf{ret} \}`

So it has an exit everywhere, which is totality, and the same exit on
operands that refine others, which is all that monotonicity asks of a
terminator. The values it returns are its operands, which the interpreter
passes on as they are, so refining them refines what the caller gets.
$`\mathsf{ret}` is an exception to poison propagation, so these are the
only obligations it has.
:::

:::readable Koan.Core.unreachable_exit Koan.Core.unreachable_total Koan.Core.unreachable_monotone (pin := Koan.OpTotal) (pin := Koan.OpMonotone) (pin := Koan.Core.unreachableExit) (pin := Koan.Core.Op.exit?) (pin := Koan.instDialectDenoteCoreDialectSetM) (fingerprint := "15446157638181807898")
*Theorem: $`\mathsf{unreachable}` is total and monotone.* Under koan's
execution rules, $`\mathsf{unreachable}` ends in UB and in nothing else,
and so it is
{ref "The-koan-specification--Execution--Poison-classes"}[total] and
{ref "The-koan-specification--Execution--Poison-classes"}[monotone].

By its {ref "The-koan-specification--Execution--Control-flow-rules"}[rule],
its exit on the empty operand vector, its only one, is UB:

$$`\mathrm{exit}_{\mathsf{unreachable}}() = \{ \text{UB} \}`

UB is an exit, so it has one everywhere, which is totality. UB allows
anything, so whatever the exit is on operands that refine the empty
vector, UB allows it, which is monotonicity. $`\mathsf{unreachable}` is an
exception to poison propagation, so these are the only obligations it has.
:::
