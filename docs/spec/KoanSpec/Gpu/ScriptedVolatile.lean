import VersoManual
import Koan.Gpu.ScriptedVolatile
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Answering a volatile operation in a script" =>

:::moduleDocs (fingerprint := "10151977788016430437")
:::

:::readable Koan.Gpu.ScriptActs Koan.Gpu.Scripted Koan.Gpu.ReadAnswer Koan.Gpu.AnswerFits (fingerprint := "4486268262046659884")
Each branch has its own cursor into the world script. A word fits when reading it at the types of the observed reply reproduces its exact typed values and ordered actions.
:::

:::readable Koan.Gpu.VolatileAct Koan.Gpu.answerVolatile Koan.Gpu.consumeVolatileAs Koan.Gpu.consumeVolatile (fingerprint := "10767202457650514903")
First check the actual access in the current traced state. A fault returns its reason with an unchanged cursor. A valid access needs one scripted answer, typed at its actual result types. A store takes an empty answer. A load takes one value. A successful response records the act, installs the resulting state and advances the cursor once. Each world records the act in its own act type: the sum's world records it as is, and a callback world records it as an ordinary phase.
:::

:::readable Koan.Gpu.answerVolatile_step Koan.Gpu.consumeVolatileAs_step Koan.Gpu.consumeVolatileAs_keeps (fingerprint := "4638050986783291446")
An access either leaves the state as it was or consumes exactly one answer and records exactly one act. It therefore never lengthens the script.
:::

:::readable Koan.Gpu.ReadFits Koan.Gpu.answerVolatile_sound Koan.Gpu.consumeVolatileAs_sound Koan.Gpu.answerFits_read Koan.Gpu.consumeVolatile_sound (fingerprint := "3446576699493484359")
A world's fit relation must accept each act that its reader produced from a word at the access's types. Then every accepted path, including UB at the access, belongs to the installed traced rule in the core or the dialect sum, with each act mapped into the world's act type. The accumulated event prefix and the remaining answers are the ones reached by that path. The sum's own world meets this requirement.
:::
