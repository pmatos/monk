import VersoManual
import Koan.Execution.CallbackCompletedFinite
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Finitely many completed steps of a waiting declaration" =>

:::moduleDocs (fingerprint := "8734615670161809057")
:::

:::readable Koan.CallInteraction.CompletedStep Koan.CallInteraction.CompletedStep.outcome (fingerprint := "2553262541133797848")
A completed step of a waiting declaration at the body fuel `U`: the configuration's call, the world's callback, and the body's return at `U` from the response's state, with the traces agreeing with the answer stream. A body that runs out of fuel contributes a placeholder.
:::

:::readable Koan.CallInteraction.completed_steps_finite Koan.CallInteraction.completed_steps_finite_one (fingerprint := "8516085272244919490")
At a fixed body fuel a configuration has finitely many completed steps, given the world's answers: the calls are finitely many and each body has finitely many returns at that fuel. At the two fuels of a short move they are finitely many too, which is the `One` case of the branch selection.
:::
