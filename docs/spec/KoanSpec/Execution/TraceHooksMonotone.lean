import VersoManual
import Koan.Execution.TraceHooksMonotone
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on places of a call, monotone in the traced layer, which renders
`Koan.Execution.TraceHooksMonotone` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Places of a call, monotone in the traced layer: readable blocks" =>

:::moduleDocs (fingerprint := "10570210360564534130")
:::

:::readable Koan.TraceRefinedBy.pure Koan.TraceRefinedBy.bind (pin := Koan.TraceRefinedBy) (fingerprint := "8833681833173671571")
*Theorems: refinement of computations is kept by binding.* `pure` refines
`pure` on values that are related, and a sequence refines a sequence when
its first computation refines the other's and each continuation, on related
values, refines the other's.
:::

:::readable Koan.HooksTraceMonotone Koan.HooksTraceMonotone.of_default Koan.HooksTraceMonotone.resultSlots Koan.HooksTraceMonotone.enterArgs Koan.HooksTraceMonotone.leaveResults (pin := Koan.HooksStateMonotone) (fingerprint := "16662527983843186081")
*Definition and theorems: places that are monotone.* What a call does at
the places of a signature (#53) is monotone in the traced layer when, from
traced states that refine others, the slot of a result is a slot it may be
from the others; and on a value that refines another, what a callee
receives as an argument, and what a call gives as a result with a slot,
refine what they are on the other, with the same slot. Each way a place
may end is then allowed by a way it may end from the others, after acts
that its own refine. It is the traced form of `HooksStateMonotone`. The
default hooks are monotone, and so are the places of a whole signature
when each is. The theorems that compare a call in two traced runs take it.
:::

:::readable Koan.TraceState.ExitRefined Koan.TraceState.ExitRefined.exit Koan.TraceEnd.Allows.exit Koan.HooksLeaveExit Koan.HooksTraceMonotone.leaveExit (fingerprint := "8902598732298056514")
*Definitions and theorems: results monotone once the frame is left.*
Traced states $`s` and $`s'` are compared as they are, $`s \sqsubseteq s'`,
or, when a condition $`Q` holds, once their innermost frames are left; both
give $`s \sqsubseteq s'` once the frames are left, and ways of ending that
allow others still do with their frames left. What a call gives as its
results, given their slots, is monotone once the innermost frame is left:
on results that refine others, from traced states that refine the others',
or, at places that do the default, whose frames, left, refine the others', each
way it may end is allowed by a way it may end on those others, the traced
states compared once the frame is left. Monotone places give it: from
traced states that refine others by their monotonicity, and at places that do the default because the results are given as
they are. A black box
speaks of a traced state only once the frame is left, and only when the places of the functions that run do the default
(#293); a call that copies a result out of the callee's
frame, as an `sret` result is (#53), needs that frame's units, which the
frame, left, no longer shows, so no weaker comparison would do.
:::
