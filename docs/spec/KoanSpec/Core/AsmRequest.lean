import VersoManual
import Koan.Core.AsmRequest
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "What observable assembly shows" =>

:::moduleDocs (fingerprint := "14153618932941299237")
:::

:::readable Koan.Core.AsmRequest (fingerprint := "539035338629563645")
The request carries the block, result types, arguments, readable handles and the projected units of each handle. A handle identifies the allocation even when an intervening, unreadable handle was skipped.
:::

:::readable Koan.Core.AsmRequest.IsRefinedBy Koan.Core.AsmRequest.isRefinedBy_refl Koan.Core.AsmRequest.isRefinedBy_trans (fingerprint := "11127599762446086759")
Related requests agree on the block, signature and readable handles. Each operand and memory unit may become more defined. This relation is reflexive and transitive.
:::
