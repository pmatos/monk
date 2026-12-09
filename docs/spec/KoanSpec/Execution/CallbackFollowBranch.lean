import VersoManual
import Koan.Execution.CallbackFollowBranch
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "The branch of a callback run, with its call origins" =>

:::moduleDocs (fingerprint := "14548330309357669750")
:::

:::readable Koan.CallInteraction.CCfg.Origin (fingerprint := "14575356630123336760")
The origin of a waiting declaration: the pair of frames the call was made from, on operands that refine each other, the calls that reached the request's phases, the frame guard at the origin, and the exchange paths from the request to the pair's current phase, at the budgets they start and stop at.
:::

:::readable Koan.CallInteraction.CCfg.Branch Koan.CallInteraction.CCfg.Branch.run Koan.CallInteraction.CCfg.Branch.back (fingerprint := "7206362442485186209")
A pair of configurations of the whole-branch proof is a followed pair that carries the origin of its call when it waits, at the exchange budgets it starts and stops at. A pair of frames starts with no origin, and a waiting pair goes on with the closed pair when the world resumes both calls: the new origin's paths are the extended ones.
:::

:::readable Koan.CallInteraction.CCfg.Origin.returned (fingerprint := "6822405810413106403")
At the first phase of a waiting pair, a world that finishes both calls resumes a guarded pair: each call's whole dispatch returns at no fuel, so the guard closes at the resumed frames by the conditions at the origin.
:::
