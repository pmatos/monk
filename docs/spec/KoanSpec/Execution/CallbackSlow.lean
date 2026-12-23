import VersoManual
import Koan.Execution.CallbackSlow
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "The fuel of a callback run that returns" =>

:::moduleDocs (fingerprint := "10513121334630666912")
:::

:::readable Koan.CallInteraction.after_ret Koan.CallInteraction.enter_ret_inv (fingerprint := "11277480942513829127")
A path that returns after a marked trace returns after the rest of that trace. A frame that returns runs a body that returns.
:::

:::readable Koan.CallInteraction.exchange_ret_le Koan.CallInteraction.program_ret_le Koan.CallInteraction.enter_ret_le (fingerprint := "16414437121510687120")
Let `W` exceed the length of every chain of calls of the module by at least two. A function that returns spends at most `W` steps of fuel on each step it shows, its callbacks included. Before its first step it spends fuel only on the chain of calls that its ops start. The world’s response takes no fuel, and a function that the world calls back is a call like any other. This is the converse of the pace of a run, which bounds the steps by the fuel.
:::
