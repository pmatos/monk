import VersoManual
import Koan.Execution.CallbackBranchAnswer
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "The branch's second move: answering with a callback" =>

:::moduleDocs (fingerprint := "13082205084277980367")
:::

:::readable Koan.CallInteraction.CCfg.Branch.stepCallback Koan.CallInteraction.CCfg.Branch.stepCallbackFor (fingerprint := "13082205084277980367")
A callback of an unchanged function starts the branch of the callback's body: the body's frames run the same ops from environments that refine each other, and its ops without a callee need the dialect's monotonicity, as for any frame. The entry condition is `Conditions.invites`' `EntryFor`, or an unchanged function's `Entry`.
:::
