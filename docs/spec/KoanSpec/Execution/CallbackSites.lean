import VersoManual
import Koan.Execution.CallbackSites
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Selecting a call in the caller’s frame" =>

:::moduleDocs (fingerprint := "5131083146549678281")
:::

:::readable Koan.CallInteraction.someUB_selected Koan.CallInteraction.matchCaller (fingerprint := "16790788733860668430")
A fault in selection or dispatch can explain a target prefix from the caller. When the dispatch returns, the proof finds a matching source result, binds it in the source frame, and follows a continuation selected by the caller’s guard.
:::

:::readable Koan.CallInteraction.Selected Koan.CallInteraction.Site Koan.CallInteraction.frameStep (fingerprint := "6964176170853309844")
A call-site witness records the symbol, typed operands, marked prefix and live memory after selection. Each target call reached from guarded caller configurations can either fault earlier on the source side or supply a callee whose completed paths are allowed by the source. A tail call does the same with its callee in the caller’s place. A caller’s paths are compared once the innermost frame is left, since a tail call’s callee keeps its frame.
:::
