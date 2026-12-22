import VersoManual
import Koan.Execution.CallbackCfg
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Configurations and moves of a run with callbacks" =>

:::moduleDocs (fingerprint := "3157930326019091457")
:::

:::readable Koan.CallInteraction.CCfg Koan.CallInteraction.CCfg.state Koan.CallInteraction.CCfg.body (fingerprint := "13659587471476476282")
A configuration of a run with callbacks is either a frame that runs its ops or a declaration that waits for the world. A waiting declaration keeps its caller’s frame and call, the declaration’s symbol and parameter types, and the phase the world answers. That phase is the call’s arguments, or the values that a callback returned. At a budget, a frame’s program is its ops. A waiting declaration’s program is its exchange with the world at that budget, followed by the rest of its caller.
:::

:::readable Koan.CallInteraction.CCfg.exh Koan.CallInteraction.CCfg.ub (fingerprint := "2194028978753351731")
A configuration runs out of fuel at a budget after a marked trace when some path of its program from its state does so. It hits UB at a budget for a reason after a marked trace when some path does so.
:::

:::readable Koan.CallInteraction.CCfg.Move (fingerprint := "3920605553547861792")
A frame moves by one of its first op’s rules. An op that runs by its own rule or a jump takes one step of fuel. A call or tail call that enters a function of the module takes one step more than the rule that picks the callee, and goes to the callee's entry block's ops through one of the call's entries, after the entry's acts. A call whose callee returns at the budget `U` takes `U` steps more. A call of an external declaration leaves the frame waiting for the world’s response to the call’s arguments. A waiting declaration moves by one response of the world, which takes no fuel. The response either finishes the call, after which the caller goes on with the values it gives, or calls back a function of the module, which the move enters through one of the call's entries. When the callback returns at the budget `U`, the move takes `U` steps and one more, and the declaration then waits for the world’s response to the values the callback returned.
:::
