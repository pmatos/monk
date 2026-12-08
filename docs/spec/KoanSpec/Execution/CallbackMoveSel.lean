import VersoManual
import Koan.Execution.CallbackMoveSel
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "A move of a callback run that infinitely many paths take" =>

:::moduleDocs (fingerprint := "118805209306835646")
:::

:::readable Koan.CallInteraction.CCfg.good_move (fingerprint := "118805209306835646")
Take a configuration whose run shows a stream at unboundedly many budgets, for each number of acts. It goes on by a move to a configuration whose run shows the stream after the move’s acts, with deadlines less the move’s steps. The move shows the stream’s first acts, and each deadline after them is at least its steps. Infinitely many paths take one of finitely many short moves, or call one function that returns. When those returns show unboundedly many steps, the move enters the function. When they show at most `J`, each is a return at the one budget `W * (J + 1)`, and there are finitely many of those. A function that the world calls back counts as the callee of a call.
:::
