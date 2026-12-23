import VersoManual
import Koan.Execution.CallbackNextMoves
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "A step to the next program point is a chain of moves" =>

:::moduleDocs (fingerprint := "13111326594388827974")
:::

:::readable Koan.CallInteraction.Env.bind_inv (fingerprint := "15440116415119184242")
Binding results that succeeds pairs as many names as values, placed before the environment.
:::

:::readable Koan.CallInteraction.exchange_moves Koan.CallInteraction.Next.moves (fingerprint := "18096951343725732190")
A completed exchange of a waiting declaration that returns values of its results' types is a chain of moves to its caller's frame: a `back` for each callback that returns, then the world's `finish`. So every step of a frame to its next program point is a chain of moves: an op by its own rule or a jump is one move, a call of a function of the module that returns is one `ret` move, and a call of a declaration is its `request` followed by its exchange, or, for a marked one, its `frame` followed by the exchange inside its frame.
:::

:::readable Koan.CallInteraction.leaveCall_ret_inv Koan.CallInteraction.framedCall_ret_inv Koan.CallInteraction.framedCall_of_exchange Koan.CallInteraction.framed_moves (fingerprint := "17464003567488840706")
What is left of a marked call that returns gives values of its call's result types, which leave the slots. So a framed call that returns has completed its exchange with such values, left the slots and then the frame, and every such exchange is a path of the call that returns them. A completed exchange of a framed call is a chain of moves to its caller's frame: a `frameBack` for each callback that returns, then the `frameFinish`.
:::
