import VersoManual
import Koan.Core.AsmReadLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "The read-set obligation for assembly" =>

:::moduleDocs (fingerprint := "11206473046892003322")
:::

:::readable Koan.Core.asmResolveAction_congr Koan.Core.asmResolveValue_congr Koan.Core.AsmViewAgree.writable Koan.Core.asmEscapes_congr (fingerprint := "11726684136022961111")
Resolving an allocation reference uses the same handles in corresponding views. The ability to write escaped memory depends on liveness, mutability, size and the declared memory set. Those facts also agree in these views.
:::

:::readable Koan.Core.finishAsm_replay Koan.Core.answerAsm_replay Koan.Core.keyedAction_replay Koan.Core.answerPureAsm_replay (fingerprint := "7995406414606676466")
A matching answer still resolves its pointer values. Its ordered or keyed memory actions can be replayed, and the same final values pass the poison and type checks.
:::

:::readable Koan.Core.traceAsm_unread_return Koan.Core.traceAsm_unread_ub Koan.Core.asmMemoryStep_readsNot (fingerprint := "7629209899307649883")
A return and a fault each have a corresponding path after modifying unread units. The correspondence fixes the same oracle, request and answer. Projecting it to the memory execution proves that the operation does not read the omitted memory.
:::

:::readable Koan.Core.asm_readsNot (fingerprint := "10211304219512343415")
Projecting the read laws to the memory execution proves that assembly does not read the memories its declared effects omit.
:::
