import VersoManual
import Koan.Execution.TraceEntersOnce
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on calls that enter their callees in one way, which renders `Koan.Execution.TraceEntersOnce`
(ADR-2026-11-05-2012). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Calls that enter their callees in one way: readable blocks" =>

:::moduleDocs (fingerprint := "5795447171622106869")
:::

:::readable Koan.TraceM.OkOnce Koan.TraceM.OkOnce.bindRelation (fingerprint := "12025683702233048679")
*Definition and theorem: one good end.* A traced computation _ends well
once_ when, from each state, all of its good ends give the same value and
the same state, whatever acts they show. Pure values end well once, and a
bind of computations that end well once ends well once.
:::

:::readable Koan.SetM.Determinate Koan.SetM.Determinate.pure Koan.SetM.Determinate.ub Koan.SetM.Determinate.of_fun Koan.SetM.Determinate.bind Koan.SetM.Determinate.map Koan.SetM.Determinate.liftMem (fingerprint := "3605211657100284095")
*Definition and theorems: one outcome with memory.* A computation of the
state layer over the set monad is _determinate_ when, from each state, it
has at most one outcome. Pure values, UB, a computation that gives its
state's value at once, binds and maps of determinate computations are
determinate. A determinate computation with memory, lifted onto the traced
state, ends well once.
:::

:::readable Koan.EntersOnce.of_okOnce (fingerprint := "3174670669333036712")
*Theorem: entries from computations that end well once.* When what a
call does at each place of a signature ends well once, two entries of a
call on the same arguments, from the same traced state, end in the same
state and give the callee the same environment, for a call and for a tail
call: the slots, the arguments the callee receives and the state after
each are the same, and the environment binds the callee's parameters to
those arguments.
:::

:::readable Koan.MemHooksDeterminate Koan.EntersOnce.ofLift (fingerprint := "920261983872110006")
*Definition and theorem: entries of lifted hooks.* A dialect's hooks are
_determinate_ when, wherever a run names its memories, what a call does at
each place of a signature is determinate with memory. When the traced
hooks are the rules with memory, lifted, and those are determinate, the
dialect's calls enter their callees in one way in the layer of marked
traces, since marking the acts of a lift changes nothing.
:::
