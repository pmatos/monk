import VersoManual
import Koan.Execution.CallbackSteps
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "The moves of a callback run are steps" =>

:::moduleDocs (fingerprint := "11110950794239489134")
:::

:::readable Koan.CallInteraction.CCfg.Move.tStep (fingerprint := "11110950794239489134")
Every move of a run with callbacks is a step over half steps, when every op and response shows exactly its step. The moves of a run can then be joined, one after the other, into a run that diverges.
:::
