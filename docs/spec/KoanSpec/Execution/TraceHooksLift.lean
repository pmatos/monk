import VersoManual
import Koan.Execution.TraceHooksLift
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on hooks lifted from memory to the traced layer, which renders `Koan.Execution.TraceHooksLift`
(ADR-2026-11-05-2012). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Hooks lifted from memory to the traced layer: readable blocks" =>

:::moduleDocs (fingerprint := "4492869817484662766")
:::

:::readable Koan.TraceM.mapActs_liftMem Koan.Silent.liftMem (fingerprint := "11468648578062418653")
*Theorems: a lift shows nothing.* A computation with memory, lifted onto
the memories of the traced state, shows no act: mapping its acts changes
nothing, and every path of it is silent.
:::

:::readable Koan.TraceHooksLift Koan.TraceHooksLift.of_liftsMem (fingerprint := "17490453285015206070")
*Definition: hooks lifted from memory.* A dialect's traced layer lifts its
hooks from memory when, wherever a run names its memories, what a call
does at each place of a signature in the traced layer is the dialect's
rule with memory there, lifted onto the memories of the traced state. A
dialect whose traced rules are all its rules with memory, lifted, lifts
its hooks.
:::

:::readable Koan.TraceHooksSilent.ofLift Koan.TraceHooksFinite.ofLift Koan.TraceHooksMonotone.ofLift Koan.TraceHooksLaws.ofLift (fingerprint := "7501288171250740950")
*Theorems: lifted hooks obey the traced laws.* Hooks lifted from memory
show nothing; they have finitely many outcomes in the traced layer, given
the world's answers, when they have finitely many with memory; and they
are monotone in the traced layer when they are with memory. So they meet
the laws that the traced refinement theorems ask of a dialect's hooks.
:::

:::readable Koan.TraceHooksDefaultOn.ofLift Koan.HooksFollowMem.ofLift (fingerprint := "15871380121720015624")
*Theorems: lifted defaults and silent paths.* Hooks lifted from memory do
the default in the traced layer at the places of the functions of a list
where they do with memory, as a black box that a tail call reaches needs
(#293); and each world-free result of a hook with memory has a matching
silent path in the traced layer.
:::
