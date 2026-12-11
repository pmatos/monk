import VersoManual
import Koan.Execution.CallbackFollowFrame
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "The source follows the target's frame by a block of moves" =>

:::moduleDocs (fingerprint := "8987936198393142064")
:::

:::readable Koan.CallbackWorld.Unfinished Koan.CallbackWorld.Unfinished.run (fingerprint := "5794763586398762560")
The target's branch leaves unfinished, from its configuration `j`, the exchange that it waits on there when no later configuration is reached from it by the world's answers to that exchange. A frame waits on no exchange, so it leaves none unfinished.
:::

:::readable Koan.CallbackWorld.Followed Koan.CallbackWorld.Followed.next (fingerprint := "18370296073945417467")
At the target's configuration `j` the source is followed when it allows the target's stream from there, or reaches by a chain of moves a framed configuration that the guard pairs with a later configuration `j'`, where the target's exchange is unfinished, after acts that the target's moves between them refine. A single source move to a configuration that the guard pairs with the target's next one is such a chain.
:::
