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

:::moduleDocs (fingerprint := "1400799404144786624")
:::

:::readable Koan.TraceHooksLaws Koan.TraceHooksLaws.of_default Koan.TraceHooksDefaultOn.or_stepAt (pin := Koan.TraceHooksSilent) (pin := Koan.TraceHooksFinite) (pin := Koan.TraceHooksMonotone) (fingerprint := "4278064491502531424")
*Definition and theorems: the laws of a dialect's hooks.* The traced
theorems that follow a target's run with a source's, through calls,
divergence included, ask three things of what a call does at the places of
a signature, wherever a run names its memories: that it shows nothing, so a
call's entry and exit take no step of their own and show no act; that it
has finitely many outcomes, given the world's answers, so a diverging run
goes on through one of finitely many entries; and that it is monotone, so
the source's entry allows the target's and what it gives as a call's
results is monotone once the callee's frame is left. Hooks that do the
default in the traced layer satisfy all three.

Where a tail call reaches a black box, the theorems also ask that the
hooks do the default at the places of the function that runs and of both
modules' functions, or that there be no black box, until a black box can
speak of tail calls (#293); the default in the traced layer at those
places gives it in the traced layer of marked traces.
:::
