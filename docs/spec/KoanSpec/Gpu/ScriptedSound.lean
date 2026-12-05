import VersoManual
import Koan.Gpu.ScriptedSound
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Scripted paths in the observed semantics" =>

:::moduleDocs (fingerprint := "18360189139670529578")
:::

:::readable Koan.Gpu.WorldPath.Admitted Koan.Gpu.WorldPath.Follows Koan.Gpu.worldTree_admitted (fingerprint := "1613506393293822378")
Every program path reported by the scripted tree occurs in the function’s observed semantics at the same work item, arguments and fuel. It has the same return, undefined behaviour, exhaustion or stuck result, and the same visible acts after erasing internal ticks. Each act consumes the next matching typed answer, and together they account for the complete input script.
:::
