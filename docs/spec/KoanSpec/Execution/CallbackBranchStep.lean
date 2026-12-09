import VersoManual
import Koan.Execution.CallbackBranchStep
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "The branch's first move: requesting a declaration" =>

:::moduleDocs (fingerprint := "14411793218054384977")
:::

:::readable Koan.CallbackWorld.CCfg.Branch.stepRequest (fingerprint := "14411793218054384977")
A followed pair of frames whose target requests a declaration becomes a waiting pair of the branch: the successor pair waits at the request's phases with the same declaration, environment refinement and gate, and it carries the call's origin — the pre-argument frames, the two calls, and the guard at the origin.
:::
