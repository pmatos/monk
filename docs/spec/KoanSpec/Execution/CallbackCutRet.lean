import VersoManual
import Koan.Execution.CallbackCutRet
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Cutting a callback run that returns" =>

:::moduleDocs (fingerprint := "5473761170531000499")
:::

:::readable Koan.CallInteraction.program_cut_ret Koan.CallInteraction.enter_cut_ret (fingerprint := "17599517137015002811")
A return of a program with callbacks, or of an entered function, cut to a smaller budget, has two ways to end. It returns with as many fewer steps left. Or it runs out of fuel after a prefix of its marked trace, having spent at most `W` steps of fuel on each step that prefix shows. Before the first step it spent fewer than `W`, on the chain of calls that its ops start. An entered function's cut return ends as its body's does, when what a call does at the places of a signature shows no step. A path that returns is made of paths that return, so the proof follows only those, by strong induction on the smaller budget.
:::
