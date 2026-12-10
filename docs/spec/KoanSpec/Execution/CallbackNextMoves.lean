import VersoManual
import Koan.Execution.CallbackNextMoves
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "A step to the next program point is a chain of moves" =>

:::moduleDocs (fingerprint := "9704627115269708734")
:::

:::readable Koan.CallInteraction.Env.bind_inv (fingerprint := "15440116415119184242")
Binding results that succeeds pairs as many names as values, placed before the environment.
:::

:::readable Koan.CallInteraction.exchange_moves Koan.CallInteraction.Next.moves (fingerprint := "16956542617990116579")
A completed exchange of a waiting declaration that returns values of its results' types is a chain of moves to its caller's frame: a `back` for each callback that returns, then the world's `finish`. So every step of a frame to its next program point is a chain of moves: an op by its own rule or a jump is one move, a call of a function of the module that returns is one `ret` move, and a call of a declaration is its `request` followed by its exchange.
:::
