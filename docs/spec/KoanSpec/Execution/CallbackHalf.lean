import VersoManual
import Koan.Execution.CallbackHalf
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Half steps of a callback run" =>

:::moduleDocs (fingerprint := "13829642801619527571")
:::

:::readable Koan.CallInteraction.CCfg.pend Koan.CallInteraction.CCfg.half Koan.CallInteraction.CCfg.halfFuel Koan.CallInteraction.CCfg.pend_le (fingerprint := "12477871448724361894")
A waiting declaration has one half step still to take, and a frame has none. At `2 n` or `2 n + 1` half steps a frame has the paths of the budget `n`. A waiting declaration has them one half step later, and before that only the empty trace. A move of `F` steps of fuel takes `2 F` half steps between configurations of the same kind, one fewer into a waiting declaration and one more out of it. So a response of the world takes one.
:::

:::readable Koan.CallInteraction.CCfg.tStep_half (fingerprint := "1262369048247587606")
A move is a step over half steps when, at each budget, one of three things holds. The configuration has shown part of the move’s trace. It has shown all of it just before it waits. Or it goes on, after the trace, by every path of the next configuration at a suitable budget.
:::

:::readable Koan.CallInteraction.CCfg.exh_zero Koan.CallInteraction.resume_exh Koan.CallInteraction.enter_exh Koan.CallInteraction.enter_zero Koan.CallInteraction.wait_exh_resume Koan.CallInteraction.CCfg.pick_exh (fingerprint := "5531556488510643451")
These are the paths that run out of fuel. A frame with none does so at once, and no function returns with none. When a called function’s body runs out, so does the call. A waiting declaration runs out alike whatever fuel its caller resumes with, if that is at least the exchange’s. When the rule that picks a callee leaves no step for the call, the frame runs out after the rule’s acts.
:::
