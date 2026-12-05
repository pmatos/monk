import VersoManual
import Koan.Gpu.ScriptedAsmSound
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Scripted assembly paths in the observed semantics" =>

:::moduleDocs (fingerprint := "15614884119386593219")
:::

:::readable Koan.Gpu.WorldPath.Traced Koan.Gpu.worldAsmTree_admitted (fingerprint := "5371182449644629739")
Every program path reported by the scripted tree with assembly occurs in the run with assembly at the same work item, arguments, fuel and keyed table. It has the same return, undefined behaviour, exhaustion or stuck result, and the same acts. A return also keeps its memory and escaped allocations. Each act consumes the next fitting script word, and together they account for the complete script.
:::
