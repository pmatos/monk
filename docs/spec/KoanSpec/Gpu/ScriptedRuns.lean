import VersoManual
import Koan.Gpu.ScriptedRuns
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Running a script on the core and GPU" =>

:::moduleDocs (fingerprint := "7562923845032336148")
:::

:::readable Koan.Gpu.ScriptActs Koan.Gpu.Scripted Koan.Gpu.ReadAnswer Koan.Gpu.AnswerFits (fingerprint := "4486268262046659884")
A script reader receives the result types at the current call. A raw entry matches the observed answer when reading it at those types gives exactly its typed values and ordered memory actions. Each branch has its own cursor into the input script.
:::

:::readable Koan.Gpu.consumeCall Koan.Gpu.scriptCall Koan.Gpu.scriptCall_sound (fingerprint := "3247175034271390560")
A call consumes its next answer and records precisely the act admitted by the sum’s traced external-call rule. A short script, an unreadable typed value, an inaccessible handle or an invalid action yields a script diagnostic. Returned program pointers use the allocation behind the handle in the state after the actions.
:::

:::readable Koan.Gpu.scriptDenote Koan.Gpu.scriptRules (fingerprint := "9143747564523676471")
Ordinary core and GPU operations run against the current memories, including the effects of earlier external calls. Their operation, exit and choice rules, together with the scripted declaration rule, satisfy the hypotheses for simulating a whole function.
:::

:::readable Koan.Gpu.WorldPath Koan.Gpu.worldEndParts Koan.Gpu.worldEnd Koan.Gpu.worldTree (fingerprint := "3781272040305608508")
A run starts in its module’s initialized memories and enters the selected function’s frame. Each resulting path reports the acts in chronological order. A successful return includes its values, escaped allocations, final memories and the exported globals of the module's own table, each bound to its placed allocation. Undefined behaviour, exhaustion and a stuck evaluator retain the acts reached before them. If script responses remain, the path reports a script mismatch.
:::
