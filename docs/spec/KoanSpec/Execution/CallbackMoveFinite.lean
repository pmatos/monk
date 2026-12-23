import VersoManual
import Koan.Execution.CallbackMoveFinite
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Finitely many moves of a callback run" =>

:::moduleDocs (fingerprint := "8011671455568272767")
:::

:::readable Koan.CallInteraction.CCfg.calls_finite Koan.CallInteraction.CCfg.moves_finite (fingerprint := "8011671455568272767")
So a configuration calls finitely many functions, after finitely many acts that agree with an answer stream, from finitely many traced states. It also has finitely many moves of at most two steps of fuel whose acts agree with the stream, a marked call's frame and the callbacks the world makes from inside it included.
:::
