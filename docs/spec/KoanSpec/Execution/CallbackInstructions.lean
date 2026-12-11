import VersoManual
import Koan.Execution.CallbackInstructions
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Paths through an instruction" =>

:::moduleDocs (fingerprint := "1884188720411523797")
:::

:::readable Koan.CallInteraction.CallPath Koan.CallInteraction.picked_zero Koan.CallInteraction.callPath_iff (fingerprint := "16883095523413170607")
Selection of a fixed or indirect callee has three possible paths. It can exhaust the budget during a pick, fault during selection, or reach a particular symbol and run its call and continuation. The characterization also accounts for the case where a pick has no instruction left.
:::

:::readable Koan.CallInteraction.Head Koan.CallInteraction.head_iff (fingerprint := "11701507385030895433")
A nonstuck instruction with fuel either follows a successor, returns, faults at a terminator or ordinary operation, continues after an ordinary operation, follows a call path, or makes a tail call. A tail call either faults or runs out of fuel while it picks its callee, or runs that callee in the caller’s place, its arguments given through their places. The characterization retains the actual marked trace and memory at each step.
:::
