import VersoManual
import Koan.Core.IndirectCallMemory
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Indirect calls with memory" =>

:::moduleDocs (fingerprint := "13692797688021321498")
:::

:::readable Koan.Core.indirect_pick_lift Koan.Core.picked_callable (fingerprint := "11084103978955674966")
Resolving a pointer reads its module table and preserves the initial memory state. Every selected name passes the supplied test in that state.
:::

:::readable Koan.Core.tail_pick_lift (fingerprint := "13825464589458210385")
An indirect tail call resolves its callee as an indirect call does: it reads its module table, keeps the memory state, and picks a name only when the supplied test passes. A run supplies whether its module can tail-call the name.
:::

:::readable Koan.Core.op_memPickTotal Koan.Core.op_memPickMonotone Koan.Core.indirectSet_finite (fingerprint := "4892642396269907201")
Resolution either returns one compatible name or yields UB. It is total and finite from any state, and monotone in the operands and the permitted names.
:::

:::readable Koan.Core.Op.notPicked_of_propagates (fingerprint := "8055496017235025287")
Resolving a callee has its own poison rule. An operation classified as propagating poison never performs this selection.
:::
