import VersoManual
import Koan.Execution.TraceHooks
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the default hooks in the traced
layer, which renders `Koan.Execution.TraceHooks` (ADR-2026-11-05-2012). Each
block explains declarations of that module and pins their fingerprint; the
build fails when the Lean changes under it.
-/

#doc (Manual) "The default hooks in the traced layer: readable blocks" =>

:::moduleDocs (fingerprint := "13095120076128149747")
:::

:::readable Koan.TraceHooksDefault Koan.TraceHooksDefault.stepAt (pin := Koan.HooksDefault) (fingerprint := "2280636931083066661")
*Definition and theorem: the default hooks in the traced layer.* A
dialect's places do the
{ref "The-koan-specification--Execution--Where-a-call-starts-its-callee"}[default]
in the traced layer when, at every layout, naming of memories and items of
the run, its semantics in the traced layer makes no slot and gives each
argument and result as it is. They then do the default in the layer of
marked traces too, where each act of a place's trace would be a marked act:
a pure computation shows no act, so the place shows no step.

The theorems that compare two traced runs call by call asked for this
until stage 3d-2 of #53. They now ask for the laws of what a call does at
the places of a signature that they use, which the default hooks satisfy,
and pair each entry of a callee in the two runs; they keep the default
hooks only where a tail call reaches a black box (#293).
:::

:::readable Koan.TraceHooksDefault.of_liftsMem (pin := Koan.MemHooksDefault) (pin := Koan.LiftsMem) (fingerprint := "15661075572496033517")
*Theorem: from memory to the traced layer.* A dialect whose ops show no
event, its semantics in the traced layer the lift of its semantics with
memory, does the default in the traced layer when it does with memory,
wherever a run names its memories: the lift of a pure computation is pure.
:::
