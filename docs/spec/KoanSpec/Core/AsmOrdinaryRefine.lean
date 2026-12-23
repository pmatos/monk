import VersoManual
import Koan.Core.AsmOrdinaryRefine
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Argument refinement for assembly-free core code" =>

:::moduleDocs (fingerprint := "12959512868459637307")
:::

:::readable Koan.Core.Op.ordinaryMonotone Koan.Core.Op.ordinaryPickMonotone Koan.Core.Op.ordinary_liftsSetM Koan.Core.ordinary_lawfulMonotone Koan.Core.ordinary_memHooksMonotone Koan.Core.ordinary_memHooksDefaultOn Koan.Core.ordinary_placesIgnoreMemory (fingerprint := "14457490435459128548")
Ordinary instructions preserve their memory monotonicity and their lifting law. An indirect call, tail or not, selects its callee as the full interpreter does, so its selection stays monotone. The ordinary restriction admits exactly their behavior at reachable sites of an assembly-free entry.

The restriction copies a call's $`\mathsf{byval}` arguments and
$`\mathsf{sret}` results as the full interpreter does (#53), so its places
are monotone with memory, ignore the memories where they declare none, and
do the default at the places of functions with no such marker.
:::

:::readable Koan.Core.ordinary_args_refined Koan.Core.args_isRefinedBy_of_no_reachable_assembly (fingerprint := "14207127810389631940")
Refining the arguments preserves the behavior of such an entry and its callees. No additional agreement on an assembly operation is needed for code which cannot execute it.
:::
