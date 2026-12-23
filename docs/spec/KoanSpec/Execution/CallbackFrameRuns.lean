import VersoManual
import Koan.Execution.CallbackFrameRuns
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Runs of a marked call that waits inside its frame" =>

:::moduleDocs (fingerprint := "3707537898927591265")
:::

:::readable Koan.CallInteraction.exchange_left_le Koan.CallInteraction.resume_le (fingerprint := "10528893972396358573")
An exchange with the world that returns has at most its fuel left, and so its caller resumes in the same way at any larger fuel.
:::

:::readable Koan.CallInteraction.run_after_bind Koan.CallInteraction.run_after_leaveFrame (fingerprint := "10543934964860579794")
A continuation whose path holds after a trace holds after the same trace once it is bound to what comes before it, or once the frame is left.
:::

:::readable Koan.CallInteraction.leaveCall_left Koan.CallInteraction.framedCall_left_le Koan.CallInteraction.framed_resume (fingerprint := "15474676879580184722")
What is left of a framed call returns with at most its fuel, so a caller resumes in the same way at any larger fuel.
:::

:::readable Koan.CallInteraction.CCfg.framed_of_exchange Koan.CallInteraction.framedCall_back Koan.CallInteraction.framedCall_finish (fingerprint := "14023238118888804167")
A configuration waiting inside a marked frame runs what is left of the call, then its caller. A path of the exchange that does not return is a path of the configuration, with the frame left. A callback that returns goes on with the exchange at the values it returned. A response that finishes the call gives its results, leaves the frame and resumes the caller.
:::

:::readable Koan.CallInteraction.framedCall_exh_inv (fingerprint := "16563402557477239367")
Take a path of a framed call, with what follows it, that runs out of fuel. It goes on from the world's response in one of three ways. A response that finishes the call gives its results, leaves the frame and goes on. A callback runs out of fuel. Or a callback returns, and the exchange goes on at the values it returned, or has no fuel left for it.
:::
