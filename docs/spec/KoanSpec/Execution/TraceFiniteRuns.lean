import VersoManual
import Koan.Execution.TraceFiniteRuns
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on finitely many traces at one budget, which renders
`Koan.Execution.TraceFiniteRuns` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Finitely many traces at one budget: readable blocks" =>

:::moduleDocs (fingerprint := "1782923543173066994")
:::

:::readable Koan.ExceptStepFinite Koan.ExceptStepFinite.pure Koan.ExceptStepFinite.liftExcept Koan.ExceptStepFinite.lift Koan.ExceptStepFinite.bind Koan.ExceptStepFinite.inFrame Koan.ExceptStepFinite.inTail Koan.ExceptStepFinite.tailBody Koan.ExceptStepFinite.callWith Koan.ExceptStepFinite.callBody (fingerprint := "7553097885150538920")
*Definition.* A computation of the interpreter in the traced layer of
marked traces has finitely many outcomes when, from each state and for
each answer stream, the values it may end with, with marked traces whose
acts agree with the stream and the states, lie in one finite list.

*Theorems.* `pure` and a check have one outcome. An op's rule with finitely
many outcomes, run by the interpreter, has finitely many. A sequence of
computations with finitely many has finitely many, the second given the
rest of the stream after the first's acts. A run in a call's frame has its
ops' outcomes, its frame left.
So does a tail call's callee, in its caller's place. A {ref "The-koan-specification--Execution--Where-a-call-starts-its-callee"}[call]
has finitely many outcomes when its callee's bodies do, and so does a
call's body in its frame when its places do too.
So does a tail call's hop, when its places do.
:::

:::readable Koan.Func.traceOps_finite Koan.HooksStepFinite Koan.ExceptStepFinite.bindRelation (fingerprint := "7654843109032945645")
*Theorem.* When every op that runs by its own rule, and every external call,
has finitely many
outcomes in the traced layer of marked traces, given the world's answers,
and so does what a call does at each place of a signature, a traced run of ops at one budget has finitely many, from any environment
and traced state, calls and recursion included.

What a call does at the places of a signature has _finitely many outcomes,
given the world's answers_, when $`\mathrm{resultSlot}`,
$`\mathrm{enterArg}` and $`\mathrm{leaveResult}` each do on every input.
Computations with finitely many outcomes are kept by binds, so a call whose
places have finitely many outcomes, and whose callee's body does, has
finitely many.
:::

:::readable Koan.TraceHooksFinite Koan.TraceHooksFinite.stepAt Koan.TraceHooksFinite.of_default (pin := Koan.HooksStepFinite) (fingerprint := "16763178326238173575")
*Definition and theorems: a dialect's hooks with finitely many outcomes.*
What a call does at each place of a signature has finitely many outcomes
in the dialect's traced layer, given the world's answers, wherever a run
names its memories. Then it has them in the traced layer of marked traces,
and hooks that do the default in the traced layer have them, a pure
computation having one outcome.
:::
