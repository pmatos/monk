import VersoManual
import Koan.Core.Control
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on control-flow rules, which renders
`Koan.Core.Control` (ADR-2026-11-05-2012). Each block explains declarations
of that module and pins their fingerprint; the build fails when the Lean
changes under it.
-/

#doc (Manual) "Control-flow rules: readable blocks" =>

:::moduleDocs (fingerprint := "1928728934047045588")
:::

:::readable Koan.Core.retExit (pin := Koan.Exit) (fingerprint := "4708715603161527061")
*Definition: the rule of $`\mathsf{ret}`.* $`\mathsf{ret}` sends control
back to the caller, whatever its operands:

$$`\mathrm{exit}_{\mathsf{ret}}(v_1, \dots, v_n) = \mathsf{ret}`

Here $`\mathrm{exit}_o` is
{ref "The-koan-specification--Execution--Effects-and-op-semantics"}[where control goes]
when the terminator $`o` ends its block, and $`\mathsf{ret}` on the right
says: return from the function. The
{ref "The-koan-specification--Execution--The-interpreter"}[interpreter] then
returns the operands $`v_1, \dots, v_n` as they are, any number of them
(ADR-2026-10-29-2008), poison included: $`\mathsf{ret}` is an exception to
poison propagation that passes values on (ADR-2026-10-29-2006). It is never
UB.
:::

:::readable Koan.Core.unreachableExit (pin := Koan.Exit) (pin := Koan.Ev) (fingerprint := "5738910306545389744")
*Definition: the rule of $`\mathsf{unreachable}`.* $`\mathsf{unreachable}`
has no operands and no successors, and reaching it is immediate UB, with
the reason `unreachable reached` (ADR-2026-11-09-1548):

$$`\mathrm{exit}_{\mathsf{unreachable}}() = \text{UB}`

A producer puts $`\mathsf{unreachable}` where it knows control never goes,
such as after a call that never returns. Since a run that reaches it is UB,
a compiler may assume that no run does, and may delete the code that only
leads to it. It is an exception to poison propagation that is always UB,
which the
{ref "The-koan-specification--Execution--Poison-classes"}[poison classes]
allow (ADR-2026-10-29-2006).
:::
