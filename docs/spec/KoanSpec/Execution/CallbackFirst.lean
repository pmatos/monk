import VersoManual
import Koan.Execution.CallbackFirst
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "The first move of a callback run's path" =>

:::moduleDocs (fingerprint := "5598172611375318621")
:::

:::readable Koan.CallInteraction.CCfg.after Koan.CallInteraction.CCfg.Calls Koan.CallInteraction.CCfg.Calls.enter (fingerprint := "11989388982058027338")
A configuration calls a function in one of two ways. A frame’s first op calls its callee, after the acts of the rule that picks it. Or the world’s response to a waiting declaration calls a function back. After the function returns, the configuration goes on with its results: a frame binds them, and a declaration waits for the world’s response to them. Entering the called function is a move.
:::

:::readable Koan.CallInteraction.resume_ret_inv Koan.CallInteraction.after_exh Koan.CallInteraction.enter_exh_inv (fingerprint := "17235152393668886464")
A resumed caller that is not stuck binds the results and goes on. A path that runs out of fuel after a marked trace runs out after the rest of that trace. An entry that runs out of fuel enters a body that runs out of fuel.
:::

:::readable Koan.CallInteraction.CCfg.exh_succ (fingerprint := "8489101914706945135")
Each path of a configuration that runs out of fuel goes on in one of three ways. It takes a move of at most two steps of fuel, after which the rest runs out of fuel with as many steps fewer. A response of the world takes no fuel. Or the configuration calls a function that returns, after which the rest runs out of fuel with the steps the function left. Or the configuration is a frame with at most one step of fuel.
:::
