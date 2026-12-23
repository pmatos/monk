import VersoManual
import Koan.Execution.ExternalCallRelation
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Relating two interactive external calls" =>

:::moduleDocs (fingerprint := "9086416947851846852")
:::

:::readable Koan.CallInteraction.interactCall_related (fingerprint := "9086416947851846852")
Take a relation that relates the world's rules of two layers on every symbol, argument list and result types. It then relates two interactive external calls of the same symbol, on the same arguments and result types. An unmarked declaration is the world's rule itself. For a marked one, the hooks relate the slots, copies and results of its frame, and the rules relate the world's answer. The budgets and the callbacks' entries of the two calls may differ.
:::
