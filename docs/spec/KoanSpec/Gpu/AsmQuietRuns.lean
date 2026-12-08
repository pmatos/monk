import VersoManual
import Koan.Gpu.AsmQuietRuns
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Assembly-free entries at a GPU work-item" =>

:::moduleDocs (fingerprint := "15178588542542210744")
:::

:::readable Koan.Gpu.ordinaryMemory Koan.Gpu.ordinary_run_eq Koan.Gpu.ordinary_memRuns_eq (fingerprint := "5479709437414022772")
At each fixed work-item, ordinary GPU instructions keep their existing behavior. For an entry which cannot reach core assembly, the complete mixed interpreter has the same runs as its ordinary restriction.
:::

:::readable Koan.Gpu.ordinary_lawfulMonotone Koan.Gpu.ordinary_memMonotone Koan.Gpu.ordinary_memPickMonotone Koan.Gpu.ordinary_memHooksDefault Koan.Gpu.coreGpu_memHooksDefault (fingerprint := "6463100610176377115")
The restriction to ordinary instructions is lawful in its monotonicity. Each ordinary instruction of the sum preserves memory refinement at every work-item when its own semantics runs. An indirect call in the core dialect, tail or not, resolves in the current module table. Its selection remains monotone after lifting it into the sum.

The restriction's calls do the default at the places of a signature, as the
full interpreter's do, and so do the sum's rules with memory.
:::

:::readable Koan.Gpu.AssemblyFreeReplacement Koan.Gpu.quiet_memRuns Koan.Gpu.quiet_memRunsFrom (fingerprint := "12047195134899551035")
Callee replacement checks reachability before and after the edit, in both the caller and the callee. Equating the memory runs from arbitrary starting states transports the ordinary result to the complete interpreter.
:::
