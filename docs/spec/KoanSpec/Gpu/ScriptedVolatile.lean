import VersoManual
import Koan.Gpu.ScriptedVolatile
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Answering a volatile operation in a script" =>

:::moduleDocs (fingerprint := "1321012445979482016")
:::

:::readable Koan.Gpu.ScriptActs Koan.Gpu.Scripted Koan.Gpu.ReadAnswer Koan.Gpu.AnswerFits (fingerprint := "4486268262046659884")
Each branch has its own cursor into the world script. A word fits when reading it at the types of the observed reply reproduces its exact typed values and ordered actions.
:::

:::readable Koan.Gpu.answerVolatile Koan.Gpu.consumeVolatile (fingerprint := "3350519983076312771")
First check the actual access in the current traced state. A fault returns its reason with an unchanged cursor. A valid access needs one scripted answer, typed at its actual result types. A store takes an empty answer. A load takes one value. A successful response records the act, installs the resulting state and advances the cursor once.
:::

:::readable Koan.Gpu.answerVolatile_sound Koan.Gpu.consumeVolatile_sound (fingerprint := "10957087082967957491")
Every accepted path, including UB at the access, belongs to the installed traced rule in the core or the dialect sum. The accumulated event prefix and the remaining answers are the ones reached by that path.
:::
