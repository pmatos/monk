import VersoManual
import Koan.Execution.CallbackFinite
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Fixed-answer finiteness through callbacks" =>

:::moduleDocs (fingerprint := "6404768692843016498")
:::

:::readable Koan.CallInteraction.Marked Koan.CallInteraction.Finite Koan.CallInteraction.exchange_finite (fingerprint := "13100547695607093940")
Fix a sequence of world answers. An operation, terminator, function-pointer selection or declaration response has finitely many matching outcomes. At a fixed budget an exchange can enter only finitely many successive callback bodies on each branch. Each returning callback spent fuel on its terminator.
:::

:::readable Koan.CallInteraction.runOps_finite Koan.CallInteraction.run_finite (fingerprint := "3517891470575570748")
Following a block combines finite sets of possible next instructions, function entries and declaration responses. The whole function therefore has finitely many possible results at this budget, including the remaining fuel and traced state.
:::

:::readable Koan.CallbackWorld.finite_inject Koan.CallbackWorld.finite_mark Koan.CallbackWorld.finite_rules (fingerprint := "7422730352897845382")
Injecting ordinary acts into callback phases or adding timing marks leaves fixed-answer choices finite. The declaration response rule supplies its own finiteness from the injectivity of final answers and the exact callback request.
:::

:::readable Koan.CallbackWorld.observedRuns_finite (fingerprint := "17425642604454437009")
At any particular budget and fixed world answer stream, every exhausted public trace is a member of a finite list. Different budgets can have different lists.
:::

:::readable Koan.CallInteraction.interactCall_finite (fingerprint := "11378388318389488297")
An interactive call has finitely many outcomes when the world's rule has, on all arguments and result types: a marked declaration's frame adds only its hooks.
:::
