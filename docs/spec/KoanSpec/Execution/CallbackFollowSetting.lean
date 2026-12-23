import VersoManual
import Koan.Execution.CallbackFollowSetting
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "What following a run with callbacks assumes" =>

:::moduleDocs (fingerprint := "9917911593512617297")
:::

:::readable Koan.CallbackWorld.Setting (fingerprint := "10220643030234652499")
The setting of the source's following gathers the assumptions of `completed_refines`: the laws of the hooks, the default at the places of the function that runs and of both modules' functions where a tail call may reach a black box (#293), the conditions and tables of the replacement, the declarations, the external declaration that each call finds, and the callable symbols that both modules agree on, a monotone surface, reflexive refinement of values and the black boxes. It adds which functions are eligible: every function that the source can call is, and the blocks of an eligible function run ordinary ops. The body of each function that the source can call meets the local contract: on refined values and states that its entry conditions relate, every run of the target's replaced body, at every budget, is allowed by the source's body. The marked rules take one step for each op and request and have finitely many outcomes.
:::

:::readable Koan.CallbackWorld.Framed Koan.CallbackWorld.Ordinary.tail Koan.CallbackWorld.Framed.of_matched Koan.CallbackWorld.Framed.framed Koan.CallbackWorld.Framed.wait (fingerprint := "14767902603366261111")
A source configuration is framed when its frame, if it has one, runs an eligible function from ordinary ops. The rest of ordinary ops is ordinary, a frame with the function and ops of a framed frame is framed, and a waiting configuration and a framed call are framed.
:::

:::readable Koan.CallbackWorld.Setting.site Koan.CallbackWorld.Setting.framed_entry Koan.CallbackWorld.Setting.framed_guard Koan.CallbackWorld.Setting.framed_block (fingerprint := "17541581599301913293")
Every call of a guarded frame has a site. The frame that the source enters at an eligible function is framed, from any environment, and so is a source frame that the guard pairs with a target's entry of one. A guarded pair whose source is framed stays framed after a jump to a block of its function.
:::
