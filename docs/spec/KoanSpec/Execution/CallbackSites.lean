import VersoManual
import Koan.Execution.CallbackSites
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Selecting a call in the caller’s frame" =>

:::moduleDocs (fingerprint := "17377725245092663872")
:::

:::readable Koan.CallInteraction.someUB_selected Koan.CallInteraction.matchCaller (fingerprint := "3839954805092487485")
A fault in selection or dispatch can explain a target prefix from the caller. When the dispatch returns, the proof finds a matching source result, binds it in the source frame, and follows a continuation selected by the caller’s guard.
:::

:::readable Koan.CallInteraction.Selected Koan.CallInteraction.Site Koan.CallInteraction.frameStep (fingerprint := "12788193052459658193")
A call-site witness records the symbol, typed operands, marked prefix and live memory after selection. Each target call reached from guarded caller configurations can either fault earlier on the source side or supply a callee whose completed paths are allowed by the source. A tail call does the same with its callee in the caller’s place.
:::

:::readable Koan.CallInteraction.Entry Koan.CallInteraction.enter_iff Koan.CallInteraction.entry_allowed (fingerprint := "11122701087921548080")
Entering a function binds parameters and opens a new frame. A nonstuck return, fault or exhaustion comes from a path in that frame. A guarded pair of successful entries can use their program-point refinement to compare the completed function runs.
:::
