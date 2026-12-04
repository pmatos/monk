import VersoManual
import Koan.Core.AsmQuietRuns
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Assembly-free core entries" =>

:::moduleDocs (fingerprint := "4959885432322317631")
:::

:::readable Koan.Core.ordinaryMemory Koan.Core.ordinary_run_eq Koan.Core.ordinary_memRuns_eq (fingerprint := "9673338750737917887")
The ordinary interpreter shares the full interpreter’s instruction rules at every site reachable from this entry. Equality holds for every initial memory, argument vector and fuel budget, regardless of assembly in another function.
:::
