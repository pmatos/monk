import VersoManual
import Koan.Execution.CallbackRunsWith
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Callback runs over a chosen traced semantics" =>

:::moduleDocs (fingerprint := "14543749325355722149")
:::

:::readable Koan.CallbackRunsWith.inject Koan.CallbackRunsWith.tracedOps Koan.CallbackRunsWith.markedOps Koan.CallbackRunsWith.markedResponse (fingerprint := "5591511554511408515")
The callback runs take a traced rule for the ops, with any events and answers. Each act of an op's rule, or of what a call does at a place of a signature, becomes an ordinary phase of the callback trace. Each op shows a step before it runs; what a call does at a place of a signature shows none. A world response shows a step when it starts an external call and none when it resumes the same call after a callback.
:::

:::readable Koan.CallbackRunsWith.erase Koan.CallbackRunsWith.runsFrom Koan.CallbackRunsWith.observedRuns (fingerprint := "7473322293292702558")
Erasing the steps of a whole function run gives its run without steps, inside every callback body too. The runs from a state are the marked runs of the function from that state at a budget. The observed runs start from the module's start allocations and see each return at its end: the returned values, the memories, the escaped allocations and the module's global roots, with no addresses compared.
:::

:::readable Koan.CallbackWorld.tracedOps_eq_with Koan.CallbackWorld.markedOps_eq_with Koan.CallbackWorld.markedResponse_eq_with Koan.CallbackWorld.runsFrom_eq_with Koan.CallbackWorld.observedRuns_eq_with (fingerprint := "17238760968568151104")
At the dialect's own traced rule, these are the callback runs of the dialect: the same traced ops, marked ops and marked world responses, the same runs from a state and the same observed runs, by definition.
:::
