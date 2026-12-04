import VersoManual
import Koan.Core.AsmOrdinaryRefine
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Argument refinement for assembly-free core code" =>

:::moduleDocs (fingerprint := "6882612543990077860")
:::

:::readable Koan.Core.Op.ordinaryMonotone Koan.Core.Op.ordinary_liftsSetM Koan.Core.ordinary_lawfulMonotone (fingerprint := "12937849310939656355")
Ordinary instructions preserve their memory monotonicity and their lifting law. The ordinary restriction admits exactly their behavior at reachable sites of an assembly-free entry.
:::

:::readable Koan.Core.ordinary_args_refined Koan.Core.args_isRefinedBy_of_no_reachable_assembly (fingerprint := "14207127810389631940")
Refining the arguments preserves the behavior of such an entry and its callees. No additional agreement on an assembly operation is needed for code which cannot execute it.
:::
