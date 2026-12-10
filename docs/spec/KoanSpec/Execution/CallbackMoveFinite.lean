import VersoManual
import Koan.Execution.CallbackMoveFinite
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Finitely many moves of a callback run" =>

:::moduleDocs (fingerprint := "17698356014484086004")
:::

:::readable Koan.Listed Koan.Listed.mono Koan.Listed.or Koan.Listed.unique Koan.Listed.bind Koan.Listed.map (fingerprint := "834153123455721415")
A predicate is listed when one list holds every value that meets it. A predicate implied by a listed one is listed, and so is the union of two listed predicates. A predicate that at most one value meets is listed. Listed values, each with a list of the values it goes on to, list those values. So does the image of a listed predicate.
:::

:::readable Koan.CallInteraction.enter_finite Koan.CallInteraction.listed_calls Koan.CallInteraction.listed_tails (fingerprint := "14508546020539586798")
Let ops, rules that pick a callee and responses of the world each have finitely many outcomes, given the world’s answers. Then an entered function has finitely many outcomes at one budget. A call or tail call names finitely many callees, on finitely many arguments, after finitely many acts that agree with an answer stream, from finitely many traced states. These hold for a module whose external declarations carry no marked place (`Module.Unmarked`).
:::

:::readable Koan.CallInteraction.CCfg.calls_finite Koan.CallInteraction.CCfg.moves_finite (fingerprint := "6429186705880245385")
So a configuration calls finitely many functions, after finitely many acts that agree with an answer stream, from finitely many traced states. It also has finitely many moves of at most two steps of fuel whose acts agree with the stream. These hold for a module whose external declarations carry no marked place (`Module.Unmarked`).
:::
