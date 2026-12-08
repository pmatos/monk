import VersoManual
import Koan.Execution.CallbackFollowBranch
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "The branch of a callback run, with its call origins" =>

:::moduleDocs (fingerprint := "12188504905765861566")
:::

:::readable Koan.CallInteraction.CCfg.Origin (fingerprint := "11049152327551061788")
The origin of a waiting declaration: the two frames the call was made from, on operands that refine each other, the calls that reached the request's phases, the frame guard at the origin, and the acts the target's refine.
:::

:::readable Koan.CallInteraction.CCfg.Branch Koan.CallInteraction.CCfg.Branch.run Koan.CallInteraction.CCfg.Branch.back (fingerprint := "8321136641665858517")
A pair of configurations of the whole-branch proof is a followed pair that carries the origin of its call when it waits. A pair of frames starts with no origin, and a waiting pair keeps the origin it was given across a response of the world.
:::

:::readable Koan.CallInteraction.CCfg.Origin.returned (fingerprint := "6822405810413106403")
At the first phase of a waiting pair, a world that finishes both calls resumes a guarded pair: each call's whole dispatch returns at no fuel, so the guard closes at the resumed frames by the conditions at the origin.
:::
