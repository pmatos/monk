import VersoManual
import Koan.Execution.CallbackScript
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Reading the world at a callback boundary" =>

:::moduleDocs (fingerprint := "1872783126537408902")
:::

:::readable Koan.CallbackWorld.Reader Koan.CallbackWorld.Choice.answerOf Koan.CallbackWorld.Reader.decode Koan.CallbackWorld.Reader.Fits (fingerprint := "17676995364124999114")
The script identifies a response as a final answer or as a request for a named callback. Final values are decoded at the declaration’s result types. Callback arguments are decoded at the function’s actual parameter types. A matching word records exactly those values and actions in the corresponding phase.
:::

:::readable Koan.CallbackWorld.prepare_types Koan.CallbackWorld.decoded_fits Koan.CallbackWorld.Reader.word (fingerprint := "6976612566337382999")
A successful transfer has the expected types after resolving its handles. A decoded request and the world transition it drives therefore agree on the typed response recorded in the trace.
:::

:::readable Koan.CallbackWorld.scripted Koan.CallbackWorld.scripted_sound (fingerprint := "806477359095194891")
A valid response consumes one script word and records the same act as the general world. The script and general world agree on the selected callback, its arguments, the new state and a forbidden request’s UB. A missing or malformed response instead reports where the script failed to fit the run.
:::
