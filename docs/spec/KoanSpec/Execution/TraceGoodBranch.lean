import VersoManual
import Koan.Execution.TraceGoodBranch
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "A branch of runs that shows its stream" =>

:::moduleDocs (fingerprint := "17082316850073082059")
:::

:::readable Koan.GoodBranch Koan.GoodBranch.Silent (fingerprint := "13508932100336071552")
A branch is a sequence of runs, each going on to the next after a marked trace. Each run shows its stream at unboundedly many budgets. The next run’s stream and deadlines are those after the trace, the trace shows the stream’s first acts, and each deadline after them is at least the trace’s steps. The branch goes silent when no later trace shows a step and some later run shows nothing.
:::

:::readable Koan.GoodBranch.stream_eq Koan.GoodBranch.cons_pre Koan.GoodBranch.exhaustive Koan.GoodBranch.acts_eq (fingerprint := "6877738211504781012")
The stream of a run of the branch is the first run’s stream after the traces before it. The traces from a run show acts of its stream. A branch that does not go silent shows all of the stream, so the acts of the traces from a run, with its stream closed, are its stream. None of this depends on what a configuration is, so runs with and without callbacks both use it.
:::
