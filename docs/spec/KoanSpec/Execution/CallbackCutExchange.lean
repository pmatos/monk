import VersoManual
import Koan.Execution.CallbackCutExchange
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Cutting a returning exchange with the world" =>

:::moduleDocs (fingerprint := "10605230645526806355")
:::

:::readable Koan.CallInteraction.CutRet Koan.CallInteraction.exchange_congr (fingerprint := "2659352334748223403")
A return, cut to a budget `j` steps smaller, has two ways to end. It returns with `j` fewer steps left. Or it runs out of fuel after a prefix of its marked trace that meets a given bound. Unlike a cut of any path, this bounds the fuel by the steps of that prefix. An exchange at equal budgets is the same exchange.
:::

:::readable Koan.CallInteraction.CutRet.interactCall Koan.CallInteraction.enter_cut_of (fingerprint := "4960123726978510632")
An interactive call is cut so when the returns of the world's rule are, on all arguments and result types. A marked declaration's frame keeps its trace and its fuel around the rule's, since its slots and copies show no step when the places of a call show none. An entered function is cut so when its body is.
:::

:::readable Koan.CallInteraction.exchange_cut_ret (fingerprint := "750634154134388820")
A return of an exchange with the world is cut so when the returns of the functions it calls back are.
:::
