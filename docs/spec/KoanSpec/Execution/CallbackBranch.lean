import VersoManual
import Koan.Execution.CallbackBranch
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "The target's branch of moves, with callbacks" =>

:::moduleDocs (fingerprint := "5713714603146437278")
:::

:::readable Koan.CallInteraction.CCfg.tShows_of_half Koan.CallInteraction.CCfg.tShows_moves Koan.CallInteraction.CCfg.silent_moves (fingerprint := "493939816068379638")
A configuration that shows a stream over half steps shows it over budgets, with the same deadlines. Configurations that go on by moves, one to the next, each show the acts of all the moves after them. When no later move shows a step, the moves enter callees forever and a later configuration shows nothing. These hold for a module whose external declarations carry no marked place (`Module.Unmarked`).
:::

:::readable Koan.CallInteraction.CCfg.good_branch Koan.CallInteraction.CCfg.tShows_branch (fingerprint := "13944136019916097527")
A configuration whose run shows a stream at unboundedly many budgets starts a branch of moves. Each configuration of the branch shows, at unboundedly many budgets, the stream after the moves before it. With its stream closed, each one shows the stream at every budget, with the deadlines of the moves after it. These hold for a module whose external declarations carry no marked place (`Module.Unmarked`).
:::
