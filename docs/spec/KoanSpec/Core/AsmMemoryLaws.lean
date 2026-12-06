import VersoManual
import Koan.Core.AsmMemoryLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Memory changes permitted by assembly" =>

:::moduleDocs (fingerprint := "15028610288329468867")
:::

:::readable Koan.Core.asmMayAccess_iff Koan.Core.AsmMemoryAllowed Koan.Core.AsmMemoryAllowed.refl Koan.Core.AsmMemoryAllowed.trans (fingerprint := "11195228902442996700")
A response preserves the contents of every memory outside its write set and the allocation structure outside its allocation set. It also preserves introduced addresses as required of ordinary world actions. These properties hold before any action and compose across actions.
:::

:::readable Koan.Core.asmAlloc_allowed Koan.Core.asmStore_allowed Koan.Core.free_keeps_contents Koan.Core.asmFree_allowed (fingerprint := "15258679035894969340")
Creating a block adds a fresh allocation in its own memory. A successful store updates its destination units. Freeing a live heap block changes liveness while keeping its stored units. These changes respect their declared permissions.
:::

:::readable Koan.Core.asmAction_allowed Koan.Core.asmActions_allowed Koan.Core.finishAsm_mem Koan.Core.traceAsm_memory (fingerprint := "8224843604920377849")
Checking every action and finishing the typed results preserves the accumulated memory restrictions. The property applies to an ordered or keyed answer, including an answer with several actions.
:::

:::readable Koan.Core.asmMemoryStep_allowed (fingerprint := "9664235191795747674")
The memory-only operation satisfies the dialect obligations for writes, allocations and address preservation. The same bounds apply under any naming of the core memories.
:::

:::readable Koan.Core.asm_writesNot Koan.Core.asm_allocatesNot Koan.Core.asm_keepsAddrs (fingerprint := "16856745838464202548")
The memory-only operation satisfies the dialect obligations for writes, allocations and address preservation. The same bounds apply under any naming of the core memories.
:::
