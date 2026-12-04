import VersoManual
import Koan.Execution.Callback
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Suspending a declaration for a callback" =>

:::moduleDocs (fingerprint := "17954622480446123384")
:::

:::readable Koan.BodyResult Koan.CallInteraction Koan.defaultCallInteraction (fingerprint := "3085817854924140712")
A declaration can return through the ordinary operation rule, or suspend while a real function of its module runs. The interpreter supplies the module and a function-entry continuation. Returning from a body yields typed values and the remaining fuel. Stuckness and exhaustion propagate to the caller.
:::

:::readable Koan.CallBoundary Koan.CallResponse Koan.Respond (fingerprint := "16735983760702251751")
The world sees the original arguments on entry to the declaration. After a successful callback it sees the values returned to the same pending invocation. It may finish the invocation or request a particular module function with typed arguments.
:::

:::readable Koan.CallInteraction.exchange Koan.CallInteraction.exchange_bound Koan.CallInteraction.ofResponses (fingerprint := "12849547611495670451")
A requested callback enters its ordinary Koan body. When it returns, the world receives the result and may request another callback. Each callback uses the remaining budget of the same run. Its terminator has consumed at least one step, so the next exchange gets at most the preceding budget minus one. The bound carried for termination has no effect on a body that uses its actual budget.
:::
