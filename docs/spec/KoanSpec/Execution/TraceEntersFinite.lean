import VersoManual
import Koan.Execution.TraceEntersFinite
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on finitely many entries of a call, which renders
`Koan.Execution.TraceEntersFinite` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Finitely many entries of a call: readable blocks" =>

:::moduleDocs (fingerprint := "15453982404119836769")
:::

:::readable Koan.ExceptStepFinite.lift_cover Koan.Func.TEnters.finite Koan.Func.TTailEnters.finite (pin := Koan.HooksStepFinite) (fingerprint := "13406992261436721738")
*Theorems: finitely many entries.* The outcomes of a hook with finitely
many, from a traced state, whose acts agree with an answer stream, are in a
list. So when what a call does at each place of a signature has finitely
many outcomes, given the world's answers, a call of a function on given
arguments, from a traced state, enters it in finitely many ways whose acts
agree with an answer stream, and so does a tail call.
:::

:::readable Koan.frameEnters_finite (pin := Koan.HooksStepFinite) (fingerprint := "7070663077675130272")
The frame of a call that the world answers, its results' slots and its entered arguments, has finitely many outcomes from a traced state whose acts agree with an answer stream, when its hooks have.
:::
