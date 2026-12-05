import VersoManual
import Koan.Core.VolatileDispatch
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Selecting a volatile access" =>

:::moduleDocs (fingerprint := "13339923849705035655")
:::

:::readable Koan.Core.Op.volatileStep? Koan.Core.Op.volatileStep Koan.Core.Op.volatileStep?_eq (fingerprint := "15613243028727713572")
A volatile load or store selects its checked access from the operation and its typed operands. The selector returns no access for an ordinary operation. When the operation is volatile, extracting the selected access gives exactly the rule used by traced execution.
:::

:::readable Koan.Core.storedPtrs Koan.Core.Op.volatileAgree Koan.Core.Op.volatileAgree_of_ordinary (fingerprint := "8003163968394760152")
For a store, collect the pointers in its stored value. The source and target stores must give their worlds the same ordered handles after granting these pointers. A private destination alone grants no handle. Ordinary operations always satisfy the operation agreement.
:::
