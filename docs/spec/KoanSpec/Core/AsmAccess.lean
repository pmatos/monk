import VersoManual
import Koan.Core.AsmAccess
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Assembly access agreement" =>

:::moduleDocs (fingerprint := "13922792920186002732")
:::

:::readable Koan.Core.AsmAccessAgrees Koan.Core.AsmAccessAgrees.views (fingerprint := "5909660152781456229")
The operands, public request or silent lookup key, and the temporary handles used for execution agree at this site. Refinement of a memory includes its live blocks and their permissions.
:::

:::readable Koan.Core.asmWritable_refined Koan.Core.asmAction_refined Koan.Core.asmFold_refined (fingerprint := "18085687066853342815")
A writable allocation remains writable in the corresponding memory. Replaying a permissible sequence of world actions preserves memory refinement after each action.
:::

:::readable Koan.Core.finishAsm_refined Koan.Core.answerAsm_refined Koan.Core.asmKeyedAction_refined Koan.Core.answerPureAsm_refined (fingerprint := "4777571407913806774")
The same reply resolves through the matching handles. Its result checks, persistent escapes and writes give a matching outcome, whether it came from the ordered stream or the keyed oracle.
:::
