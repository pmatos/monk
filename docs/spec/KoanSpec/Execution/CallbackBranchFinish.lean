import VersoManual
import Koan.Execution.CallbackBranchFinish
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Finishing a call at any phase of its exchange" =>

:::moduleDocs (fingerprint := "6870048163057469548")
:::

:::readable Koan.CallInteraction.CCfg.Origin.returnedPath (fingerprint := "6870048163057469548")
At any phase the branch has reached, a world that finishes both calls resumes a guarded pair: the two paths replay the whole dispatch of each call from the request, `Next.returned` holds at the origin for both sides, and the conditions at the origin close the guard at the resumed pair.
:::
