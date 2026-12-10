import VersoManual
import Koan.Execution.TailsAt
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the callee of a tail call, which renders
`Koan.Execution.TailsAt` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "The callee of a tail call: readable blocks" =>

:::moduleDocs (fingerprint := "11218705287654074814")
:::

:::readable Koan.Func.TailsAt Koan.Func.TailsAt.le Koan.Func.TailsAt.up Koan.Func.TailsAt.down Koan.Func.TailsAt.at Koan.Func.TailsAt.picked_of_lt Koan.Func.TailsAt.callee (pin := Koan.Module.tailCallable) (fingerprint := "13497430638735441686")
*Definition: the callee of a tail call.* The terminator $`o` of the
function $`f` of the module $`M`, on the operands $`v^*`, with $`n` steps
left after its own, _tail-calls_ the symbol $`s` on the arguments $`a^*`
with $`n'` steps left for the callee, in one of two ways:

$`\frac{\mathrm{callee}(o) = \mathsf{fixed}~s}{\mathrm{tails}_M(f, o, v^*, n) = (s, v^*, n)}
\qquad
\frac{\mathrm{callee}(o) = \mathsf{picked} \quad s \in \mathrm{pick}_o(\mathrm{tailCallable}_M(t^*, \mathrm{res}(f), \mathrm{resAttrs}(f)), v^*)}{\mathrm{tails}_M(f, o, v^*, n + 1) = (s, \mathrm{tail}(v^*), n)}`

where $`t^*` is the operand types of $`o` but the first, and
$`\mathrm{res}(f)` the result types of $`f`. It is the
{ref "The-koan-specification--Execution--The-callee-of-a-call"}[call of an op]
for a proper tail call (ADR-2026-11-09-1553): the rule that picks the
callee is given the functions of the module that $`f` can tail-call.

*Theorems.* A tail call leaves its callee $`n'` steps with
$`n' \le n \le n' + 1`. With $`j` more steps after the op, the same tail
call leaves its callee $`j` more. With $`j` fewer steps, it leaves its
callee $`j` fewer, unless the callee is picked and the op leaves no step
for the call. It tail-calls the same symbol, on the same arguments, at
every budget that leaves the callee $`m` steps. A tail call that leaves
its callee fewer steps than its op leaves picks its callee. And the callee
of a tail call's op is named or picked.
:::

:::readable Koan.Func.TailsAt.source (pin := Koan.PickMonotone) (fingerprint := "4275180175356210395")
*Theorem: a tail call of the target is a tail call of the source.* Let
the operands $`v^*` refine $`v'^*` position by position, let the module
$`M'` tail-call each symbol that $`M` can tail-call, at the same types,
and let the rule of $`o` be monotone when its callee is picked. If $`o` in
$`M'`, on $`v'^*`, tail-calls $`s` on $`a'^*` with $`n'` steps, then
either $`o` in $`M`, on $`v^*`, tail-calls the same $`s` with the same
steps on arguments $`a^*` that $`a'^*` refines position by position, or
the callee of $`o` is picked and its rule, on $`v^*` in $`M`, may end with
UB, which allows anything.
:::
