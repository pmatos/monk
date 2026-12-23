import VersoManual
import Koan.Execution.TraceFinite
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on ops of finitely many outcomes, given the world's answers, which renders
`Koan.Execution.TraceFinite` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Ops of finitely many outcomes, given the world's answers: readable blocks" =>

:::moduleDocs (fingerprint := "198351343772218499")
:::

:::readable Koan.Act.Agrees Koan.Act.Agrees.of_prefix Koan.Act.agrees_append Koan.Act.Agrees.of_isRefinedPrefix (fingerprint := "2622790414986581090")
*Definition: answers by position.* An answer stream $`\alpha` gives, at
each place $`i`, an answer or none. The trace $`t` agrees with $`\alpha`
when $`\alpha(i) = \mathrm{answer}(t_i)` at each place $`i` of $`t`.

*Theorems.* A trace that starts one that agrees with $`\alpha` agrees with
it. $`t \mathbin{+\!\!+} t'` agrees with $`\alpha` exactly when $`t` does
and $`t'` agrees with $`\alpha` after the places of $`t`. A trace refined
by a prefix of one that agrees with $`\alpha` agrees with it, since
refinement of acts keeps their answers.
:::

:::readable Koan.TraceFinitelyMany Koan.StepFinitelyMany Koan.Step.actsOf_flatMap_act Koan.TraceFinitelyMany.step Koan.FinitelyMany.liftMem Koan.TraceFinitelyMany.acts Koan.TraceFinitelyMany.pure (fingerprint := "3428296939672221653")
*Definition: finitely many outcomes, given the world's answers.* A
computation $`c` of the traced layer has finitely many outcomes when, from
each traced state $`s` and for each answer stream $`\alpha`, the results
$`(a, t, s')` it may end with, whose acts $`t` agree with $`\alpha`, lie in
one finite list. UB is not counted. In the traced layer of marked traces,
the acts of each marked trace must agree.

*Theorems.* The acts of a trace, each mapped to the act of a marked trace,
are the trace. A computation with finitely many outcomes still has after a
step. A computation with finitely many outcomes with memory, lifted onto
the memories of the traced state, has finitely many in the traced layer.
A computation with finitely many outcomes still has with each act of its
traces made an act of the marked trace, and a value has one outcome.
:::

:::readable Koan.TraceFinitelyMany.ub (fingerprint := "12192445495830883844")
*Theorem.* UB has finitely many outcomes, given the world's answers: its
only one, UB with an empty trace.
:::

:::readable Koan.OpsTraceFinite Koan.OpsStepFinite Koan.OpsOneStep Koan.TraceM.step_ticks (fingerprint := "1170332612748382469")
*Definition: the hypothesis.* $`\mathrm{OpsTraceFinite}`: every op that
runs by its own rule, an op with no callee, has finitely
many outcomes in the traced layer, given the world's answers, on every
operands, as an op that is not a terminator and as a terminator, and so
does every external call, at every symbol, arguments and result types, and
the rule of every op that picks its callee, whatever the run says it can
call. $`\mathrm{OpsStepFinite}` is the same in the traced layer of marked
traces. $`\mathrm{OpsOneStep}`: every path of every op, of every external
call and of every rule that picks a callee shows exactly one step.

*Theorem.* After a step, each act of its traces an act of the marked trace,
every path of a computation shows exactly one step.
:::

:::readable Koan.DialectTrace.stepAt_oneStep Koan.OpsTraceFinite.stepAt (fingerprint := "15925354957091835293")
*Theorems: the step keeps the hypothesis.* In the traced layer of marked
traces, at $`\ell`, $`\rho` and $`L`, every path of every op and of every
external call shows exactly one step, and ops and external calls with
finitely many outcomes by the dialect's rules have finitely many there.
:::

:::readable Koan.OpsTraceFinite.ofOpLift Koan.OpsTraceFinite.ofLift Koan.OpsTraceFinite.ofMem (fingerprint := "8709140903512335999")
*Finite branching.* When ordinary ops lift finite memory rules, their
outcomes remain finite. The external-call rule supplies its own proof
at fixed world answers. A dialect that lifts the external rule as well
discharges this condition with its single UB outcome.
:::
