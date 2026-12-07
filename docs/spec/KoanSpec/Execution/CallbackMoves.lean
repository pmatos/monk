import VersoManual
import Koan.Execution.CallbackMoves
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Moves of a run with callbacks go on and hit UB" =>

:::moduleDocs (fingerprint := "4943449862848675010")
:::

:::readable Koan.CallInteraction.dispatch_func Koan.CallInteraction.dispatch_decl (fingerprint := "16424435973247739515")
A call of a function of the module dispatches to that function’s entry. A call of a declaration that the module declares at the call’s types dispatches to an exchange with the world on the call’s arguments.
:::

:::readable Koan.CallInteraction.resume_up Koan.CallInteraction.CCfg.up Koan.CallInteraction.enter_up (fingerprint := "9263666314610828555")
With more fuel, a resumed caller, an entered function and a configuration’s program each return with as many more steps left, after the same acts. Their UB stays as it is.
:::

:::readable Koan.CallInteraction.exchange_left_le Koan.CallInteraction.resume_le Koan.CallInteraction.wait_ub_resume (fingerprint := "6624616463673949102")
An exchange with the world returns with at most the steps of fuel it was given. A caller resumed with the values of a return runs the same at any budget of at least the steps that return left. So a waiting declaration hits the same UB whatever budget its caller resumes with, as long as that budget is at least the exchange’s.
:::

:::readable Koan.CallInteraction.CCfg.Move.ub (fingerprint := "15254042913131093351")
When the configuration that a move goes on to hits UB, the configuration it comes from hits the same UB at some budget, after the move’s marked trace followed by the marked trace of that UB.
:::
