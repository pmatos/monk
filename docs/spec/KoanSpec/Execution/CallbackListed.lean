import VersoManual
import Koan.Execution.CallbackListed
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Finitely many calls of a callback run" =>

:::moduleDocs (fingerprint := "17934566446354534445")
:::

:::readable Koan.Listed Koan.Listed.mono Koan.Listed.or Koan.Listed.unique Koan.Listed.bind Koan.Listed.map (fingerprint := "834153123455721415")
A predicate is listed when one list holds every value that meets it. A predicate implied by a listed one is listed, and so is the union of two listed predicates. A predicate that at most one value meets is listed. Listed values, each with a list of the values it goes on to, list those values. So does the image of a listed predicate.
:::

:::readable Koan.CallInteraction.enter_finite Koan.CallInteraction.listed_calls Koan.CallInteraction.listed_tails Koan.CallInteraction.listed_callbacks (fingerprint := "313894680698521337")
Let ops, rules that pick a callee and responses of the world each have finitely many outcomes, given the world’s answers. Then an entered function has finitely many outcomes at one budget. A call or tail call names finitely many callees, on finitely many arguments, after finitely many acts that agree with an answer stream, from finitely many traced states. So does the world's response to a declaration, at a callback.
:::
