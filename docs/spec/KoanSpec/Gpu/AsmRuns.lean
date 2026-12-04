import VersoManual
import Koan.Gpu.AsmRuns
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Possible assembly worlds in a mixed module" =>

:::moduleDocs (fingerprint := "2168124899144394054")
:::

:::readable Koan.Gpu.asmRunAt Koan.Gpu.asmMemoryRuns (fingerprint := "7209654205982432946")
A mixed module uses a single oracle across core and GPU instructions and across calls. GPU rules keep the real work-item coordinates. Projecting the result retains the final memories and escaped handles for each possible run.
:::
