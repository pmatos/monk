import VersoManual
import Koan.Execution.TraceObligations
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on monotonicity in the traced layer, which renders
`Koan.Execution.TraceObligations` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Monotonicity in the traced layer: readable blocks" =>

:::moduleDocs (fingerprint := "16153777875630298147")
:::

:::readable Koan.Step.IsRefinedBy Koan.Step.list_isRefinedBy_refl (pin := Koan.instHRefinementStep) (fingerprint := "15470488941565981722")
*Definition: refined marked traces.* An element of a marked trace is
refined by another when both are a step $`\mathsf{tick}`, or both are acts
and the second refines the first. Marked traces refine one another element
by element.

*Theorem.* A marked trace refines itself when every act does.
:::

:::readable Koan.List.IsRefinedPrefix Koan.List.isRefinedPrefix_nil Koan.List.IsRefinedPrefix.append_left Koan.List.IsRefinedPrefix.append_right (fingerprint := "14165552045167435739")
*Definition: a refined prefix.* The list $`l` is a refined prefix of $`l'`
when $`l'` starts with a list $`m` such that $`l \sqsubseteq m`, element by
element. The empty list is one of every list.

*Theorems.* A refined prefix stays one after both lists are preceded by
lists that refine element by element, and after the second is followed by
any list.
:::

:::readable Koan.Step.actsOf_isRefinedBy Koan.Step.flatMap_act_isRefinedBy Koan.Step.actsOf_isRefinedPrefix Koan.Step.flatMap_act_isRefinedPrefix (fingerprint := "8752501742195246877")
*Theorems: acts and refined marked traces.* When $`m \sqsubseteq m'`, then
$`\mathrm{acts}(m) \sqsubseteq \mathrm{acts}(m')`; when $`m` is a refined
prefix of $`m'`, so is $`\mathrm{acts}(m)` of $`\mathrm{acts}(m')`. Mapping
each act $`a` to the act $`\mathsf{act}~a` of a marked trace keeps
refinement and refined prefixes.
:::

:::readable Koan.TraceState.isRefinedBy_refl Koan.TraceState.isRefinedBy_trans Koan.TraceState.IsRefinedBy.enter Koan.TraceState.IsRefinedBy.exit (pin := Koan.instHRefinementTraceState) (fingerprint := "15074260855498553356")
*Definition: refined traced states.* A traced state $`\langle S, E\rangle`
is refined by $`\langle S', E'\rangle` when $`S \sqsubseteq S'` and
$`E = E'`: the same allocations escaped, in the same order, so the world
names each by the same handle.

*Theorems.* A traced state refines itself, refinement of traced states is
transitive, and entering or leaving a frame keeps refinement.
:::

:::readable Koan.TraceEnd.trace Koan.TraceEnd.trace_after (fingerprint := "17124150241415700193")
*Definition: the trace of a way of ending.* A way of ending of the traced
layer, with a result or with UB, shows a trace. After the trace $`t`, it
shows $`t` first.
:::

:::readable Koan.TraceEnd.Allows Koan.TraceEnd.Allows.of_ub Koan.TraceEnd.Allows.after (fingerprint := "5353975554058303500")
*Definition: one way of ending allows another.* By the relation $`r` on
what they give, a way of ending of the source allows one of the target
when:

* both end with a result, $`(a, t, s)` and $`(b, t', s')`, with
  $`r(a, b)`, $`t \sqsubseteq t'` and $`s \sqsubseteq s'`; or
* the source hits UB after the acts $`t`, and $`t` is a refined prefix of
  the target's trace, whatever the target then does.

A result never allows UB.

*Theorems.* UB after no act allows every way of ending, and a way of
ending that allows another still does after traces that refine each
other.
:::

:::readable Koan.TraceRefinedBy (fingerprint := "3339246181450052888")
*Definition: a traced computation refined by another.* By the relation
$`r`, $`c'` refines $`c` when, from traced states $`s \sqsubseteq s'`,
each way that $`c'` may end from $`s'` is allowed by a way that $`c` may
end from $`s`.
:::

:::readable Koan.ExtTraceProgress Koan.ExtTraceProgress.bind (fingerprint := "7653666786815053516")
*Obligation and theorem.* For every symbol, argument vector, result signature and state, a traced external rule admits at least one outcome. Every successful reply has exactly the result types requested by the call. Consequently its values pass the interpreter's type check and can be bound to the result names of a valid call. UB is also an outcome.
:::

:::readable Koan.CallInputRel Koan.ExtAgree.always Koan.ExtTraceMonotone Koan.ExtTraceMonotone.of_ub (pin := Koan.DialectExtCall) (fingerprint := "8152243713648601731")
*Definition: an external-call rule monotone in the traced layer.* An
input relation compares the argument lists and states before entering a frame. An
_agreement_ of two external calls uses this relation; the one that always holds is the default. In the traced
layer, the external-call rule is monotone at the symbol $`g`, the operand
types $`\vec{t}` and the result types $`\vec{r}`, under an agreement, when,
on arguments $`\vec{v} \sqsubseteq \vec{v}'` of the types $`\vec{t}`, from
traced states $`s \sqsubseteq s'` on which the two calls agree, each way
that $`\mathrm{ext}(g, \vec{v}', \vec{r})` may end from $`s'` is allowed by
a way that $`\mathrm{ext}(g, \vec{v}, \vec{r})` may end from $`s`, by
refinement of its results. The core uses agreement on the allocations
that both calls let escape, in handle order. The obligation is not narrowed to declared
symbols, since one guarded by its agreement can hold at every symbol.

*Theorem.* An external-call rule that is UB, with the same reason at every
symbol, is monotone under every agreement: UB that shows no act allows every
way of ending.
:::

:::readable Koan.TraceAgree Koan.TraceAgree.calls Koan.TraceAgree.instCoeCall (fingerprint := "17256314496203283267")
*Definition.* Each dialect specifies which inputs must agree at an
external call and at an operation that runs by its own rule. Both tests
default to true. A dialect with only an external-call agreement can keep
using it through the call-only specialization. The two tests can see
different operands. A call may hand out every pointer argument, while a
volatile store hands out only the pointers in its stored value.
:::

:::readable Koan.OpTraceMonotone Koan.OpTracePickMonotone Koan.TraceMonotoneOps Koan.Func.TraceOpsMonotone Koan.Func.TraceOpsMonotone.enter Koan.Func.TraceOpsMonotone.jump (fingerprint := "2849218350802967644")
*Definition: an op monotone in the traced layer.* Consider an op whose
operands $`\vec{v} \sqsubseteq \vec{v}'` and input states are ordered by
refinement. For a nonterminator whose inputs satisfy its agreement, the
results of its own rule on $`\vec{v}'` refine those on $`\vec{v}`. A
terminator goes to the same place. The external-call rule is monotone at a symbol $`g` and the
types $`\vec{t}` of the operands and $`\vec{r}` of the results of a call
when, on arguments $`\vec{v} \sqsubseteq \vec{v}'` of the types
$`\vec{t}`, what it runs on $`\vec{v}'` refines what it runs on
$`\vec{v}`, by refinement of its results. A rule that is UB is monotone,
since UB that shows no act allows every way of ending. The rule of an op
that picks its callee is monotone when, on operands that refine others,
from traced states that refine others, and where the run can call at least
the same symbols, what it picks refines what it picks on those others: UB,
or the same symbol. The ops of a list, or of a function's blocks, are
monotone when each that runs by its own rule meets its obligation under
the operation's agreement, and each terminator meets its exit obligation; the external-call rule is monotone under the agreement
at the symbol and types of each other op that names a symbol, which goes to
that rule when no function has the symbol; and each op whose callee is
picked has a monotone rule to pick it, a tail call's included, and, for
an op in place, the external-call rule is monotone under the agreement at
every symbol for its operands but the first and its results.

*Theorems.* A run of such a function starts, and jumps, to the ops of one
of its blocks, all monotone.
:::
