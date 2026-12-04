import VersoManual
import Koan.Core.AsmHandleRenaming
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Allocation identities behind assembly handles" =>

:::moduleDocs (fingerprint := "2177872317438895124")
:::

:::readable Koan.Core.AsmHandlesUnder.cons Koan.Core.AsmHandlesUnder.length Koan.Core.AsmHandlesUnder.index Koan.Core.AsmRef.handle_under Koan.Core.AsmRef.ptrHandle_under (fingerprint := "12804922571341718152")
The same public handle number refers to corresponding program allocations. Injectivity prevents two distinct source allocations from collapsing when the operation extends its handle table.
:::

:::readable Koan.Core.asmMap_resolve Koan.Core.AsmUnit.resolve_under Koan.Core.AsmAction.resolve_under Koan.Core.AsmValue.resolve_under (fingerprint := "15111093697896401487")
Resolving pointer fragments, destinations and returned values gives the same public ordinals on each side, including references to allocations created earlier in the response.
:::
