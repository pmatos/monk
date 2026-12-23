import VersoManual
import Koan.Execution.CallbackCfg
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Configurations and moves of a run with callbacks" =>

:::moduleDocs (fingerprint := "14289497898686722015")
:::

:::readable Koan.CallInteraction.CCfg Koan.CallInteraction.CCfg.state Koan.CallInteraction.CCfg.body (fingerprint := "4175623104322555063")
A configuration of a run with callbacks is a frame that runs its ops, a declaration that waits for the world, or a marked declaration's call that waits for the world inside its own frame. A waiting declaration keeps its caller’s frame and call, the declaration’s symbol and parameter types, and the phase the world answers. That phase is the call’s arguments, or the values that a callback returned. A framed call also keeps its results' attributes and slots. At a budget, a frame’s program is its ops. A waiting declaration’s program is its exchange with the world at that budget, followed by the rest of its caller. A framed call's program is what is left of the call inside its frame (`framedCall`), followed by the rest of its caller.
:::

:::readable Koan.CallInteraction.CCfg.exh Koan.CallInteraction.CCfg.ub (fingerprint := "2194028978753351731")
A configuration runs out of fuel at a budget after a marked trace when some path of its program from its state does so. It hits UB at a budget for a reason after a marked trace when some path does so.
:::

:::readable Koan.CallInteraction.CCfg.Move (fingerprint := "10577274491568572135")
A frame moves by one of its first op’s rules. An op that runs by its own rule or a jump takes one step of fuel. A call or tail call that enters a function of the module takes one step more than the rule that picks the callee, and goes to the callee's entry block's ops through one of the call's entries, after the entry's acts. A call whose callee returns at the budget `U` takes `U` steps more. A call of an unmarked external declaration leaves the frame waiting for the world’s response to the call’s arguments. A call of a marked one gives its results their slots and enters the declaration's frame with its arguments, and then waits there for the world's response to the slots and those arguments. A waiting declaration moves by one response of the world, which takes no fuel. The response either finishes the call, after which the caller goes on with the values it gives, or calls back a function of the module, which the move enters through one of the call's entries. When the callback returns at the budget `U`, the move takes `U` steps and one more, and the declaration then waits for the world’s response to the values the callback returned. A framed call moves in the same ways, asking the world only for the results that its slots leave to it, and its finish gives the call's results from the slots and the world's values and leaves the frame.
:::
