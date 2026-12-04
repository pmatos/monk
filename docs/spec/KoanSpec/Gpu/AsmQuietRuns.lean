import VersoManual
import Koan.Gpu.AsmQuietRuns
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Assembly-free entries at a GPU work-item" =>

:::moduleDocs (fingerprint := "2809977609810808127")
:::

:::readable Koan.Gpu.callee_ne_picked Koan.Gpu.ordinaryMemory Koan.Gpu.ordinary_run_eq Koan.Gpu.ordinary_memRuns_eq (fingerprint := "6442484716434693499")
At each fixed work-item, ordinary GPU instructions keep their existing behavior. For an entry which cannot reach core assembly, the complete mixed interpreter has the same runs as its ordinary restriction.
:::

:::readable Koan.Gpu.AssemblyFreeReplacement Koan.Gpu.quiet_memRuns Koan.Gpu.quiet_memRunsFrom (fingerprint := "2381540585736449099")
Callee replacement checks reachability before and after the edit, in both the caller and the callee. Equating the memory runs from arbitrary starting states transports the ordinary result to the complete interpreter.
:::
