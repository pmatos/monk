import VersoManual
import Koan.Execution.CallbackCutExchange
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Cutting a returning exchange with the world" =>

:::moduleDocs (fingerprint := "17575365949911051470")
:::

:::readable Koan.CallInteraction.CutRet Koan.CallInteraction.exchange_congr (fingerprint := "2659352334748223403")
A return, cut to a budget `j` steps smaller, has two ways to end. It returns with `j` fewer steps left. Or it runs out of fuel after a prefix of its marked trace that meets a given bound. Unlike a cut of any path, this bounds the fuel by the steps of that prefix. An exchange at equal budgets is the same exchange.
:::

:::readable Koan.CallInteraction.exchange_cut_ret (fingerprint := "9433042137935122242")
A return of an exchange with the world is cut so when the returns of the functions it calls back are.
:::
