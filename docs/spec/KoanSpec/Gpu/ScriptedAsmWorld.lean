import VersoManual
import Koan.Gpu.ScriptedAsmWorld
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Assembly in a scripted core and GPU run" =>

:::moduleDocs (fingerprint := "10159561100039082589")
:::

:::readable Koan.Gpu.AsmActs Koan.Gpu.AsmScripted Koan.Gpu.callAct Koan.Gpu.assemblyAct Koan.Gpu.ReadAsm Koan.Gpu.AsmFits (fingerprint := "12083884495960198612")
One ordered script answers both external calls and observable assembly. A call's act always returns, while an assembly act either returns or reports the fault its block declares. A script word fits a call act when it reads as that call's answer, and an assembly act when it reads as that block's response at its result types.
:::

:::readable Koan.Gpu.consumeAsmCall Koan.Gpu.asmScriptCall Koan.Gpu.asmTraceCall Koan.Gpu.consumes_callAct Koan.Gpu.asmScriptCall_sound (fingerprint := "15554851118912326421")
An external call consumes its answer exactly as in a world that answers calls only, and records its acts as returning assembly-world acts. Each accepted call is the traced call of the run with assembly, with the same acts, results and memory.
:::

:::readable Koan.Gpu.asmScriptDenote Koan.Gpu.asmScriptHooks Koan.Gpu.asmWorldRun Koan.Gpu.asmWorldRun_assembly Koan.Gpu.asmWorldRun_ordinary Koan.Gpu.asmWorldRun_exit Koan.Gpu.asmWorldRun_pick (fingerprint := "937503617202982366")
An assembly block takes its response from the script, or from the keyed table when it is not observable. Every other operation, and what a call does at each place of a signature, keeps its ordinary memory rule. The target semantics runs assembly at the same keyed table and answers external calls as the traced run does.

The scripted rules with assembly do the default at the places of a
signature, as the rules with memory in the tree do.
:::

:::readable Koan.Gpu.asmScriptRules Koan.Gpu.worldAsmTree (fingerprint := "15528157851333857043")
Each operation and call of the scripted interpreter is sound for the run with assembly. The scripted tree with assembly runs a function from the module's start state and reports each path's end together with its observed acts.
:::
