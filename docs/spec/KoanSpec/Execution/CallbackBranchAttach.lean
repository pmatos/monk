import VersoManual
import Koan.Execution.CallbackBranchAttach
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Attaching a call's answer to its exchange path" =>

:::moduleDocs (fingerprint := "10415677538129915701")
:::

:::readable Koan.CallInteraction.PathToPhase.return_step (fingerprint := "10471541660650763992")
The exchange's answer at budget `m`: the callback response, the body's return at `enter m`, and the resumed `.returned` wait at `min k (m - 1)`; it is one `resume` step ending at the resumed wait.
:::

:::readable Koan.CallInteraction.PathToPhase.extend (fingerprint := "294876027930071646")
A path that reaches the waiting pair extends by the exchange's answer at its stop budget `m`, its trace followed by the response's and the body's, and stops at `min k (m - 1)` at the resumed `.returned` wait.
:::
