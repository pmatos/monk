import VersoManual
import Koan.Core.VolatileLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Refinement of volatile accesses: readable blocks" =>

:::moduleDocs (fingerprint := "598478241884600470")
:::

:::readable Koan.Core.readVolatileReply_congr Koan.Core.volatileLoadStep_isRefinedBy (fingerprint := "12436431271138737323")
*Theorems.* States with the same ordered handles read the same volatile
reply as the same local value. A load on refining pointers from refining
states permits the same answer and produces refining traces. A poison
source pointer faults before the world is asked. At a defined pointer the
ordinary load checks agree.
:::

:::readable Koan.Core.volatileStoreUnits_isRefinedBy Koan.Core.volatileStoreStep_isRefinedBy (fingerprint := "825224799512945830")
*Theorems.* Encoding a refining integer, float or pointer gives refining
units. A store on refining inputs from refining states permits a refining
trace and state when both values grant the same handles in order. At a
defined pointer, the memory write faults for the same reason or leaves
refining memories. A private pointer replacing poison in the stored value
can grant a new handle in the target, so the handle condition is essential.
:::
