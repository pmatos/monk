import VersoManual
import Koan.Gpu.AsmRuns
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Possible assembly worlds in a mixed module" =>

:::moduleDocs (fingerprint := "16750236350371919260")
:::

:::readable Koan.Gpu.asmRunAt Koan.Gpu.asmMemoryRuns (fingerprint := "5792113406099205424")
A mixed module uses a single oracle across core and GPU instructions and across calls. GPU rules keep the real work-item coordinates. Projecting the result retains the final memories and escaped handles for each possible run.
:::
