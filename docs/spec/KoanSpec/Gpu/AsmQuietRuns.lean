import VersoManual
import Koan.Gpu.AsmQuietRuns
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Assembly-free entries at a GPU work-item" =>

:::moduleDocs (fingerprint := "16235272881011863112")
:::

:::readable Koan.Gpu.ordinaryMemory Koan.Gpu.ordinary_run_eq Koan.Gpu.ordinary_memRuns_eq (fingerprint := "1745737603659227971")
At each fixed work-item, ordinary GPU instructions keep their existing behavior. For an entry which cannot reach core assembly, the complete mixed interpreter has the same runs as its ordinary restriction.
:::

:::readable Koan.Gpu.ordinary_lawfulMonotone Koan.Gpu.ordinary_memMonotone Koan.Gpu.ordinary_memPickMonotone (fingerprint := "368839346181333760")
The restriction to ordinary instructions is lawful in its monotonicity. Each ordinary instruction of the sum preserves memory refinement at every work-item when its own semantics runs. An indirect call in the core dialect resolves in the current module table. Its selection remains monotone after lifting it into the sum.
:::

:::readable Koan.Gpu.AssemblyFreeReplacement Koan.Gpu.quiet_memRuns Koan.Gpu.quiet_memRunsFrom (fingerprint := "2381540585736449099")
Callee replacement checks reachability before and after the edit, in both the caller and the callee. Equating the memory runs from arbitrary starting states transports the ordinary result to the complete interpreter.
:::
