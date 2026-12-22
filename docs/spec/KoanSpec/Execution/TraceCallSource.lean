import VersoManual
import Koan.Execution.TraceCallSource
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on a traced call of the target, followed back, which renders
`Koan.Execution.TraceCallSource` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "A traced call of the target, followed back: readable blocks" =>

:::moduleDocs (fingerprint := "8559272026568624368")
:::

:::readable Koan.Func.TCallsAt.source Koan.Func.TCallsAt.extMonotone (pin := Koan.Func.TCallsAt) (pin := Koan.OpTracePickMonotone) (fingerprint := "4804680660873803862")
*Theorems: a traced call of the target is one of the source.* Let the
operands $`\vec{v}` refine $`\vec{v}'`, the traced state $`s` refine
$`s'`, the module $`M'` call each symbol that $`M` can call, and the rule
of the op be monotone in the traced layer when its callee is picked. A
call of the op in $`M'` on $`\vec{v}'` from $`s'` to a symbol, after the
acts $`t_0'`, is a call in $`M` on $`\vec{v}` from $`s` to the same symbol
with the same steps, on arguments that the target's refine, after acts
that the target's refine one by one, from a traced state that the
target's refines; or the source's rule is UB after acts that the target's
first show, refined. When the
external-call rule is monotone, under an agreement of external calls, at
the symbol and types of each op that names its callee, and at every symbol
for the types of each op that picks it, it is monotone under that
agreement at the symbol and types of every call of the op.
:::

:::readable Koan.Result.InStep Koan.TraceEnd.Allows.exitFrame Koan.TraceEnd.Allows.ub_prefix (fingerprint := "16701715939694165404")
*Definition: in step.* What a source's run of ops ends with allows, in
step, what the target's ends with when both return, the second values
refining the first's, with the same steps left, or both run out of fuel.

*Theorems.* Leaving a frame keeps one way of ending allowing another. UB
after acts
$`t` that are a refined prefix of $`t'` allows every way that the target
ends after $`t'`.
:::

:::readable Koan.Func.traceCall_allowed Koan.Func.traceTail_allowed (pin := Koan.Result.InStep) (fingerprint := "17598360813000399977")
*Theorems: a callee's end, allowed.* When what a call does at the places
of a signature is monotone in the traced layer, the way a call's callee
ends, in its frame, in the target is allowed by a way it ends in the
source, when the callee's run of ops from each of the source's entries is
allowed by it from each of the target's that refines it; UB at a place is
allowed by UB of the source's call. The way a proper tail call's callee
ends, in its caller's place, is allowed in the same way, from its entries
with its caller's frame left and a fresh one entered
(ADR-2026-11-09-1553).
:::

:::readable Koan.Func.TTailsAt.source (pin := Koan.Func.TTailsAt) (pin := Koan.OpTracePickMonotone) (fingerprint := "9448108210243983209")
*Theorem: a traced tail call of the target is one of the source.* Under
the hypotheses of the theorem on calls, with the target able to tail-call
each symbol that the source can, a tail call of the op in the target is a
tail call in the source to the same symbol, on arguments that the target's
refine, after acts that the target's refine one by one, from a traced
state that the target's refines; or the source's rule that picks the
callee is UB after acts that the target's first show, refined.
:::
