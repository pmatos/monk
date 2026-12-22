import VersoManual
import Koan.Execution.TraceHooksLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on what the traced refinement theorems ask of a dialect's hooks, which renders
`Koan.Execution.TraceHooksLaws` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "What the traced refinement theorems ask of a dialect's hooks: readable blocks" =>

:::moduleDocs (fingerprint := "14954149629055768800")
:::

:::readable Koan.TraceHooksLeaveExit Koan.TraceHooksLeaveExit.of_default (pin := Koan.HooksLeaveExit) (fingerprint := "16232858626180814052")
*Definition and theorem: a dialect's results, monotone once the frame is
left.* What a call gives as its results is monotone once the callee's frame
is left, in the dialect's traced layer of marked traces, wherever a run
names its memories. Hooks that do the default in the traced layer give
results as they are there.
:::

:::readable Koan.TraceHooksLaws Koan.TraceHooksLaws.of_default Koan.TraceHooksDefault.or_stepAt (pin := Koan.TraceHooksSilent) (pin := Koan.TraceHooksFinite) (pin := Koan.TraceHooksMonotone) (fingerprint := "11369265857323316198")
*Definition and theorems: the laws of a dialect's hooks.* The traced
theorems that follow a target's run with a source's, through calls,
divergence included, ask four things of what a call does at the places of
a signature, wherever a run names its memories: that it shows nothing, so a
call's entry and exit take no step of their own and show no act; that it
has finitely many outcomes, given the world's answers, so a diverging run
goes on through one of finitely many entries; that it is monotone, so the
source's entry allows the target's; and that what it gives as a call's
results is monotone once the callee's frame is left, as a black box
compares traced states. Hooks that do the default in the traced layer
satisfy all four.

Where a tail call reaches a black box, the theorems also ask for the
default hooks, or for there being no black box, until a black box can
speak of tail calls (#293); the default hooks in the traced layer give that
in the traced layer of marked traces.
:::
