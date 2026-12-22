import VersoManual
import Koan.Execution.TraceMoveFinite
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on finitely many moves, which renders
`Koan.Execution.TraceMoveFinite` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Finitely many moves: readable blocks" =>

:::moduleDocs (fingerprint := "14071173173369320271")
:::

:::readable Koan.List.exists_often_of_mem (fingerprint := "2392547528714886258")
*Lemma.* When each of infinitely many numbers is related to some element
of a list, one element is related to infinitely many of them.
:::

:::readable Koan.TCfg.moves_finite Koan.TCfg.calls_finite Koan.TCfg.entries_finite (fingerprint := "16673785758733805394")
*Theorems: finitely many moves.* When every op that runs by its own
rule, every external call, every rule that picks a callee and what a call
does at each place of a signature has finitely many outcomes, given the
world's answers, a configuration has finitely many moves of at most two steps of fuel whose
acts agree with an answer stream: the outcomes of its first op, each with
the configuration it goes on to; the outcomes of its external call; the
callee it may enter; and the returns of a callee with one step of fuel. Its
first op calls finitely many functions of the module, after finitely many
steps and acts that agree with the stream, from finitely many traced
states. Two steps, not one, since an op that picks its callee spends its
rule's step and the call's before the callee runs. From each of finitely
many such calls, a function is entered in finitely many ways whose acts
agree with the stream when each call enters it in finitely many, each with
the configuration it goes on to.
:::
