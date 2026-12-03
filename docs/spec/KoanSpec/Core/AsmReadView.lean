import VersoManual
import Koan.Core.AsmReadView
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Assembly observations of unread memory" =>

:::moduleDocs (fingerprint := "1294713943175649961")
:::

:::readable Koan.Core.AsmViewAgree Koan.Core.AsmViewAgree.allocs Koan.Core.AsmViewAgree.live (fingerprint := "261807581981125343")
Two views may differ in the units of one unread memory. They have the same escaped handles and allocation shapes. In particular they agree on the liveness of every allocation.
:::

:::readable Koan.Core.AsmViewAgree.escape Koan.Core.AsmViewAgree.escapePtr Koan.Core.AsmViewAgree.escapePtrs Koan.Core.AsmViewAgree.reachable Koan.Core.AsmViewAgree.view (fingerprint := "16932709852805682949")
When reaching from a pointer, the operation consults stored pointers only in readable memories. It therefore grants the same accessible handles in the same order if only unread units change.
:::

:::readable Koan.Core.AsmViewAgree.freed Koan.Core.AsmViewAgree.pointer Koan.Core.AsmViewAgree.worldPointer Koan.Core.AsmViewAgree.worldUnit Koan.Core.AsmViewAgree.keyUnit Koan.Core.AsmViewAgree.request Koan.Core.AsmViewAgree.key (fingerprint := "5944824868940409843")
The ordered world sees the same handles and readable snapshots. Keyed execution retains the original typed operands and the same readable allocations. Neither kind of request depends on the units of an unread memory.
:::
