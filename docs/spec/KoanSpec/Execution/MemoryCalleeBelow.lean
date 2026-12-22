import VersoManual
import Koan.Execution.MemoryCalleeBelow
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on a callee's run out of fuel or return with memory, allowed below, which renders
`Koan.Execution.MemoryCalleeBelow` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "A callee's run out of fuel or return with memory, allowed below: readable blocks" =>

:::moduleDocs (fingerprint := "8922719196744042057")
:::

:::readable Koan.MemAllowedBelowOut Koan.MemAllowedBelowOut.of_someUB Koan.MemAllowedBelowOut.of_exhausted Koan.MemAllowedBelowOut.of_not Koan.MemAllowedBelowOut.of_step Koan.MemAllowedBelowOut.id_iff (pin := Koan.MemAllowedBelow) (fingerprint := "14863264350711158288")
*Definition and theorems: allowed below once the memories are mapped.*
The source at $`N` allows a target's path that runs out of fuel or
returns, below the ratio $`B`, as `MemAllowedBelow` says, with a return of
memories $`S` allowing one of $`S'` when $`F(S) \sqsubseteq F(S')`. UB at
some budget, or running out of fuel at $`N`, allows every path; a path that
hits UB or is stuck is allowed by every source; a path allowed by the rest
of a run is allowed by the whole; and with the identity it is
`MemAllowedBelow`.
:::

:::readable Koan.MemAllowedBelowOut.of_map Koan.MemAllowedBelowOut.to_map Koan.Ev.outMem_goodBelow (pin := Koan.MemAllowedBelowOut) (pin := Koan.Ev.outMem) (fingerprint := "5556762035100145777")
*Theorems: mapping the memories of a run, below.* A source allows a path
below once the memories are mapped by $`F` exactly when the source with
its returns mapped by $`F` allows the mapped path below. Mapping keeps a
path that is not stuck and is not UB so.
:::

:::readable Koan.Func.memCall_allowedBelowOut Koan.Func.memTail_allowedBelowOut (pin := Koan.MemAllowedBelowOut) (pin := Koan.MemTailCase) (fingerprint := "2470334321988615920")
*Theorem: a call, allowed below from its body.* A path of a call in the
target that runs out of fuel or returns is allowed below by the call in the
source when its body's is once the memories are mapped by $`F`, as for a
return or UB.
A tail call of the same function in both modules is allowed in the same
way when the places are monotone with memory.
:::

:::readable Koan.MemCallsRefined.callee_allowedBelow Koan.MemCallsRefined.tail_callee_allowedBelow (pin := Koan.MemCallsRefined) (pin := Koan.MemCallsBounded) (pin := Koan.MemAllowedBelowOut) (pin := Koan.MemTailCase) (fingerprint := "7670777093916401837")
*Theorems: a callee's path, followed down a budget.* A path of a call's
callee in the target, in its frame, that runs out of fuel or returns, at a
budget of at least $`\mathit{bound} + (\mathit{bound} + 1)(N_0 + 1)`, is
allowed below the ratio $`\mathit{bound} + 1` by the source's callee in
its frame at $`N_0`: the same function, by the induction, or a black box
whose runs are bounded by $`\mathit{bound}`. Such a path of a tail call's
callee is allowed by the source's callee once the memories are mapped by
$`F`, when the places are monotone with memory: the same function from the
memories with the caller's frame left
and a fresh one entered, or, when the places of both modules' functions do the default, a black
box once the
callee's frame is left.
:::
