import VersoManual
import Koan.Execution.Trace
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on traces of events, which renders
`Koan.Execution.Trace` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Traces of events: readable blocks" =>

:::moduleDocs (fingerprint := "1794308891325290565")
:::

:::readable Koan.Act (fingerprint := "14848884682498222737")
*Definition: an act.* An _act_ is an event $`e` that a run shows to the
world, with the world's answer $`a`, written $`\langle e, a\rangle`. A
dialect says what its events and answers are. A trace is a list of acts,
or, for a run that shows acts forever, an infinite sequence of them.
:::

:::readable Koan.Act.isRefinedBy_refl Koan.Act.isRefinedBy_trans (pin := Koan.instHRefinementAct) (fingerprint := "12067881527894284812")
*Definition: one act refines another.* The act $`\langle e', a'\rangle`
refines $`\langle e, a\rangle` when the event $`e'` refines $`e`, with
poison refined as for values, and the answers are the same:

$$`\langle e, a\rangle \sqsubseteq \langle e', a'\rangle \iff e \sqsubseteq e' \land a = a'`

*Theorem: refinement of acts is a preorder.* It is reflexive and
transitive when refinement of events is.
:::

:::readable Koan.TOutcome Koan.TOutcome.act? Koan.TOutcome.before (fingerprint := "7549762839347283079")
*Definition: how a traced run ends.* A traced outcome is one of:

$$`\mathsf{ret}~t~o \quad \mathsf{ub}~t~r \quad \mathsf{diverge}~t \quad \mathsf{reacts}~T`

a return of the observation $`o` after the finite trace $`t`; UB for the
reason $`r` after $`t`; silent divergence after $`t`; or an infinite trace
$`T`, of a run that shows acts forever. Its act at place $`i`,
$`\mathrm{act}_i`, is the act at that place of its trace, if there is one,
and $`\mathrm{before}_i` is the list of its first $`i` acts, or all of
them when there are fewer.
:::

:::readable Koan.TOutcome.ShowsRefined Koan.TOutcome.IsRefinedBy (pin := Koan.TOutcome.instHRefinement) (fingerprint := "4311829255926160463")
*Definition: one traced outcome allows another.* The outcome $`u` _shows_
the finite trace $`t` when, at each place $`i` of $`t`, $`u` has an act that
refines $`t_i`. A source outcome allows a target outcome in exactly these
cases:

$$`\mathsf{ub}~t~r \sqsubseteq u \iff u \text{ shows } t`

$$`\mathsf{ret}~t~a \sqsubseteq \mathsf{ret}~t'~b \iff t \sqsubseteq t' \land a \sqsubseteq b`

$$`\mathsf{diverge}~t \sqsubseteq \mathsf{diverge}~t' \iff t \sqsubseteq t'`

$$`\mathsf{reacts}~T \sqsubseteq \mathsf{reacts}~T' \iff \forall i,\ T_i \sqsubseteq T'_i`

where two finite traces refine when they have the same length and refine
act by act. So UB in the source allows only a target that first shows the
source's events, and then anything. A source that returns, falls silent or
shows acts forever allows only a target that does the same, with the same
answers, and with events and an observation that refine the source's.
:::

:::readable Koan.List.IsRefinedBy.getElem?_some Koan.TOutcome.IsRefinedBy.acts (fingerprint := "14102835871822888735")
*Theorem: a refined outcome shows the source's trace.* When $`s
\sqsubseteq u`, at each place where $`s` has an act $`a`, $`u` has an act
$`b` with $`a \sqsubseteq b`. For two lists that refine, this is
refinement at each place of the first.
:::

:::readable Koan.TOutcome.isRefinedBy_refl Koan.TOutcome.isRefinedBy_trans (fingerprint := "16201088316872742671")
*Theorem: refinement of traced outcomes is a preorder.* It is reflexive and
transitive when refinement of acts and of observations is. For
transitivity through UB, the target shows what the middle outcome shows,
and so shows what the source's UB asks for.
:::

:::readable Koan.TBehaviour Koan.TBehaviour.IsRefinedBy Koan.TBehaviour.ub_isRefinedBy (pin := Koan.TBehaviour.instHRefinement) (fingerprint := "4708501240720640180")
*Definition: a traced behaviour.* A traced behaviour is a set of traced
outcomes. A target behaviour $`B'` refines a source behaviour $`B` when
every outcome of $`B'` is allowed by some outcome of $`B`:

$$`B \sqsubseteq B' \iff \forall u \in B',\ \exists s \in B,\ s \sqsubseteq u`

*Theorem: UB before any act allows anything.* A source that may hit UB
before it shows an act is refined by every target.
:::

:::readable Koan.TBehaviour.isRefinedBy_refl Koan.TBehaviour.isRefinedBy_trans (fingerprint := "1664919804894862099")
*Theorem: refinement of traced behaviours is a preorder.* It is reflexive,
and transitive, so a pipeline of correct passes is correct, when
refinement of acts and of observations is.
:::

:::readable Koan.World Koan.TOutcome.InWorld Koan.TOutcome.before_length Koan.TOutcome.inWorld_exists (fingerprint := "6136630535898964535")
*Definition: a world.* A world $`w` answers each event $`e` from the acts
shown before it, $`w(t, e)`. A traced outcome is _shown at_ $`w` when the
answer of each of its acts is the world's answer to its event, after the
acts before it: $`a_i = w(\mathrm{before}_i, e_i)`.

*Theorem: every outcome is shown at some world.* When answers have a
default, the world that answers the event at place $`i` with the answer
there, and with the default elsewhere, shows the outcome, since the acts
before place $`i` are $`i` acts.
:::

:::readable Koan.TBehaviour.atWorld Koan.TBehaviour.isRefinedBy_iff_world (fingerprint := "11349951365920317299")
*Definition: a behaviour at a world.* $`B|_w` is the set of the outcomes of
$`B` shown at $`w`.

*Theorem: refinement holds for every world.* A target behaviour refines a
source behaviour exactly when, at every world $`w`, each outcome of
$`B'|_w` is allowed by an outcome of $`B`:

$$`B \sqsubseteq B' \iff \forall w,\ \forall u \in B'|_w,\ \exists s \in B,\ s \sqsubseteq u`

The source's outcome shows the same answers as the target's. Where the
source shows poison in an event, the target may show any value, and the
world's answer to the target's event is an answer to the source's, whose
poison may be any value (ADR-2026-11-09-1540).
:::

:::readable Koan.TOutcome.ofOutcome Koan.TBehaviour.ofBehaviour (fingerprint := "15953312541326421442")
*Definition: a behaviour with no event.* An
{ref "The-koan-specification--Execution--Outcomes-and-behaviours"}[outcome]
of M0 is a traced outcome with an empty trace:
$`\mathsf{ret}~o \mapsto \mathsf{ret}~[]~o`,
$`\mathsf{ub}~r \mapsto \mathsf{ub}~[]~r` and
$`\mathsf{fuel\_exhausted} \mapsto \mathsf{diverge}~[]`. A behaviour is the
traced behaviour of its outcomes so read.
:::

:::readable Koan.TOutcome.ofOutcome_isRefinedBy_iff Koan.TBehaviour.ofBehaviour_isRefinedBy_iff (fingerprint := "11306622949246852757")
*Theorem: with no event, traced refinement is refinement.* Two outcomes
refine as traced outcomes with empty traces exactly when they
{ref "The-koan-specification--Execution--Refinement"}[refine] as outcomes,
and two behaviours refine as traced behaviours exactly when they refine as
behaviours.
:::
