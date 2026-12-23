import VersoManual
import Koan.Gpu.AsmQuietRuns
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Assembly-free entries at a GPU work-item" =>

:::moduleDocs (fingerprint := "12956714183580498717")
:::

:::readable Koan.Gpu.ordinaryMemory Koan.Gpu.ordinary_run_eq Koan.Gpu.ordinary_memRuns_eq (fingerprint := "5479709437414022772")
At each fixed work-item, ordinary GPU instructions keep their existing behavior. For an entry which cannot reach core assembly, the complete mixed interpreter has the same runs as its ordinary restriction.
:::

:::readable Koan.Gpu.ordinary_lawfulMonotone Koan.Gpu.ordinary_memMonotone Koan.Gpu.ordinary_memPickMonotone Koan.Gpu.ordinary_memHooksMonotone Koan.Gpu.ordinary_memHooksDefaultOn Koan.Gpu.ordinary_placesIgnoreMemory (fingerprint := "17011958432177574778")
The restriction to ordinary instructions is lawful in its monotonicity. Each ordinary instruction of the sum preserves memory refinement at every work-item when its own semantics runs. An indirect call in the core dialect, tail or not, resolves in the current module table. Its selection remains monotone after lifting it into the sum.

The restriction's calls copy the core's $`\mathsf{byval}` arguments and
$`\mathsf{sret}` results and do `gpu`'s defaults, so its places are
monotone with memory, ignore the memories where they declare none, and do
the default at the places of functions with no such marker.
:::

:::readable Koan.Gpu.AssemblyFreeReplacement Koan.Gpu.quiet_memRuns Koan.Gpu.quiet_memRunsFrom (fingerprint := "12047195134899551035")
Callee replacement checks reachability before and after the edit, in both the caller and the callee. Equating the memory runs from arbitrary starting states transports the ordinary result to the complete interpreter.
:::
