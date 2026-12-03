import VersoManual
import Koan.Core.AsmWorld
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Assembly with a world" =>

:::moduleDocs (fingerprint := "15997379738358478779")
:::

:::readable Koan.Core.asmMayAccess Koan.Core.asmReach Koan.Core.asmView Koan.Core.asmReach_mem Koan.Core.asmView_mem Koan.Core.asmWritable Koan.Core.asmEscapes (fingerprint := "15618427850891416815")
The view starts with already escaped allocations and adds live pointer operands in operand order. It follows stored pointers only through a memory the block can read. Constructing the view preserves memory. An observable block or one that can write escaped memory grants its pointer operands to later world events.
:::

:::readable Koan.Core.asmReadHandles Koan.Core.asmRequest Koan.Core.AsmRead Koan.Core.AsmKey Koan.Core.AsmKey.Agrees Koan.Core.asmKeyUnit Koan.Core.asmKey (fingerprint := "5791459652315894775")
An observable request labels the reachable readable allocations by their external handles. An unobservable key identifies these allocations and pointer fragments by their program identities. The key retains each typed operand, including a defined pointer to a freed block. Such a pointer grants no access. Explicit poison keeps its own key and its result-poison obligations. The keys agree when the block, result types, operands and read contents agree, independently of traversal order.
:::

:::readable Koan.Core.asmActionPermitted Koan.Core.applyAsmAction Koan.Core.answerAsm Koan.Core.answerPureAsm (fingerprint := "14807307110315335292")
A store requires write permission in its destination memory. Allocation and free require allocation permission. The ordinary world checks bounds, liveness, allocation kind and constness. Result types must match. A poison operand propagates to all results, and producing poison on defined operands requires the declared poison effect.
:::

:::readable Koan.Core.AsmResponse Koan.Core.AsmTraceAnswer Koan.Core.AsmOracle Koan.Core.traceAsm Koan.Core.traceAsm_keyed_deterministic (fingerprint := "14649033550811767682")
An observable block asks for its own ordered answer and records it as an act. An unobservable block consults the fixed oracle and contributes no act. Either may produce undefined behavior only when the declaration permits it. A malformed response contributes no execution path. From the same state and operands under one oracle, all successful evaluations of an unobservable block have the same complete outcome.
:::

:::readable Koan.Core.asmPoisoned Koan.Core.finishAsm (fingerprint := "4826856339483582637")
Reading the results checks their types and poison policy. Temporary operand handles expire when the block cannot expose them. Handles for newly allocated world objects persist. The operands escape if a writable escaped allocation exists during the response. A dead, constant or zero-sized destination cannot expose them. A mutable allocation can expose them before a later action frees it.
:::
