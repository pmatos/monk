import VersoManual
import Koan.Execution.TraceOpsRefine
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on a traced run of ops on refined environments and states, which renders
`Koan.Execution.TraceOpsRefine` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "A traced run of ops on refined environments and states: readable blocks" =>

:::moduleDocs (fingerprint := "3411559177492424082")
:::

:::readable Koan.Func.traceOps_allowed (fingerprint := "3411559177492424082")
*Theorem: traced runs of ops in step.* When every op
with no callee of the module's functions, of the function $`f` and of
$`os` is monotone in the traced layer, and so is the external-call rule at
each of their other ops, and what a call does at the places of a
signature is monotone, then from environments
$`\varepsilon \sqsubseteq \varepsilon'` and traced states
$`s \sqsubseteq s'`, at every budget $`n`, each path of the run of $`os`
from $`\varepsilon'` and $`s'` that is not stuck is allowed in step by a
path of the run of $`os` from $`\varepsilon` and $`s`, at the same budget
$`n`: a return of values that the target's refine with the same steps
left, or running out of fuel, each after acts that the target's refine one
by one, in a traced state that the target's refines; or UB after a
refined prefix of the target's acts. Calls and recursion are included: a
call enters the same callee in both, in a frame, and its return, in step,
leaves the same steps in both; a proper tail call enters the same callee in
both, in its caller's place; a call to a declaration runs the same
external-call rule in both, which is monotone.
:::
