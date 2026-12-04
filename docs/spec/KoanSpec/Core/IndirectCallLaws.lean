import VersoManual
import Koan.Core.IndirectCallLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Indirect calls across execution models" =>

:::moduleDocs (fingerprint := "16453870216323598919")
:::

:::readable Koan.Core.pickIn_map (fingerprint := "14355648590959903283")
A morphism that preserves pure returns and UB preserves the result of resolving the operand. The executable tree and the set of runs therefore agree on the selected name.
:::

:::readable Koan.Core.indirectSet Koan.Core.indirectSet_callable Koan.Core.setPicked_callable (fingerprint := "10601579282636671779")
The set semantics has one outcome for a selector. A successful outcome carries the name accepted by the call site. A run without module items cannot identify a function allocation.
:::

:::readable Koan.Core.indirectSet_mono Koan.Core.op_pickMonotone (fingerprint := "16202610917637210931")
A more defined pointer and a larger set of compatible names preserve defined selections. An earlier UB permits either outcome after refinement.
:::
