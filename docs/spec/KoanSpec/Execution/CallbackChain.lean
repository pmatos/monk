import VersoManual
import Koan.Execution.CallbackChain
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Chains of moves of a callback run" =>

:::moduleDocs (fingerprint := "1576976988937877167")
:::

:::readable Koan.TStep.append (fingerprint := "15571070747458480376")
A step followed by a step is one step, after both traces and with both fuels.
:::

:::readable Koan.CallInteraction.CCfg.Moves Koan.CallInteraction.CCfg.Moves.tStep Koan.CallInteraction.CCfg.Moves.ub (fingerprint := "2171707022588753149")
A chain of moves is one move, or a move followed by a chain, after the concatenation of their marked traces and with the sum of their half steps of fuel. When the rules take one step for each op and request, a chain is a step over half steps, and UB of the configuration that a chain goes on to is UB of the configuration it starts from, after the chain's marked trace.
:::

:::readable Koan.CallInteraction.CCfg.tShows_half Koan.CallInteraction.CCfg.Allows.lift (fingerprint := "4953667241031438142")
A configuration whose run shows a stream at every budget shows it over half steps, with each deadline twice as long and one more. So a source that allows a stream after a chain of moves allows, before the chain, every stream that starts with acts which refine the chain's and goes on with that stream.
:::
