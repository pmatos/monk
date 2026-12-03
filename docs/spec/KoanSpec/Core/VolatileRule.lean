import VersoManual
import Koan.Core.VolatileRule
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Volatile memory access: readable blocks" =>

:::moduleDocs (fingerprint := "596739345038748988")
:::

:::readable Koan.Core.VolatileStep Koan.Core.VolatileStep.run (fingerprint := "7046171267413864572")
*Definition.* Checking the address of a volatile access either faults
immediately or produces one request. The world supplies an answer to a
request. The request, its answer, the result and the new state determine a
way the access can end. A fault shows an empty trace.

```grammar Koan.Core.VolatileStep
\mathit{step}
fault \mathsf{fault}~r
ask   \mathsf{ask}~e~k
```
:::

:::readable Koan.Core.VolatileStep.atAnswer Koan.Core.VolatileStep.run_iff_atAnswer Koan.Core.VolatileStep.finite (fingerprint := "10853254085163590950")
*Definition and theorems.* Given the next scripted answer, a valid access
returns exactly one act and the state after the access if its answer fits.
An absent or inadmissible answer gives no outcome. A fault needs no
answer. The traced rule gives exactly those outcomes that some such script
produces. At a fixed world a successful access has at most one result.
:::

:::readable Koan.Core.readVolatileReply Koan.Core.volatileLoadStep (fingerprint := "5802966433061203506")
*Definition: load.* Check the aligned access in the named memory. A volatile
load presents its result type and the projected location to the world.
It takes one value of the requested type, with each world handle read back
in the traced state. A bad handle, wrong result type, extra value or memory
action makes the reply inadmissible. The load preserves memory. For
example, at a private byte holding 3, a world that answers 7 makes the load
return 7, and the byte still holds 3.
:::

:::readable Koan.Core.volatileStoreUnits Koan.Core.volatileStoreStep (fingerprint := "3614670893830431927")
*Definition: store.* The store writes the ordinary encoding in the
destination memory and respects the alignment and write permission of the
access. A successful store shows its projected location and typed value.
Pointers in that value grant handles, including when a pointer names the
destination itself. The world supplies an empty reply with no memory
actions. An invalid access faults before it shows an event or grants a
handle.
:::
