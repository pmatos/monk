import VersoManual
import Koan.Gpu.ScriptedRuns
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Running a script on the core and GPU" =>

:::moduleDocs (fingerprint := "6552633881080763338")
:::

:::readable Koan.Gpu.consumeCall Koan.Gpu.scriptCall Koan.Gpu.scriptCall_sound (fingerprint := "3247175034271390560")
A call consumes its next answer and records precisely the act admitted by the sum’s traced external-call rule. A short script, an unreadable typed value, an inaccessible handle or an invalid action yields a script diagnostic. Returned program pointers use the allocation behind the handle in the state after the actions.
:::

:::readable Koan.Gpu.scriptDenote Koan.Gpu.scriptHooks Koan.Gpu.scriptRules (fingerprint := "16340784369177580250")
Ordinary core and GPU operations, and what a call does at each place of a signature, run against the current memories, including the effects of earlier external calls and volatile stores. A volatile access runs the selected responder in the same frame and script cursor. Their operation, exit and choice rules, together with the scripted declaration rule, satisfy the hypotheses for simulating a whole function.

The scripted rules do the default at the places of a signature, as the
rules with memory in the tree do.
:::

:::readable Koan.Gpu.WorldPath Koan.Gpu.worldEndParts Koan.Gpu.worldEnd Koan.Gpu.worldTree (fingerprint := "12734121915072309536")
A run starts in its module’s initialized memories and enters the selected function’s frame. Each resulting path reports the acts in chronological order. A successful return includes its values, escaped allocations, final memories and the exported globals of the module's own table, each bound to its placed allocation. Undefined behaviour, exhaustion and a stuck evaluator retain the acts reached before them. If script responses remain, the path reports a script mismatch.
:::
