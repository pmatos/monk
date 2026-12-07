import VersoManual
import Koan.Gpu.AsmRuns
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Possible assembly worlds in a mixed module" =>

:::moduleDocs (fingerprint := "6022181199432357234")
:::

:::readable Koan.Gpu.asmRunAt Koan.Gpu.asmMemoryRuns (fingerprint := "11907132459396542678")
A mixed module uses a single oracle across core and GPU instructions and across calls. GPU rules keep the real work-item coordinates. What a call does at each place of a signature uses its memory rule. Projecting the result retains the final memories and escaped handles for each possible run.
:::
