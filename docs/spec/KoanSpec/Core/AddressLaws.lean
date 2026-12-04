import VersoManual
import Koan.Core.AddressLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the core dialect's addresses and declared allocations, which
renders `Koan.Core.AddressLaws` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "The core dialect's addresses and declared allocations: readable blocks" =>

:::moduleDocs (fingerprint := "712315495346935213")
:::

:::readable Koan.Core.alloca_keepsAddrs Koan.Core.load_keepsAddrs Koan.Core.store_keepsAddrs Koan.Core.loadPtr_keepsAddrs Koan.Core.storePtr_keepsAddrs Koan.Core.loadFloat_keepsAddrs Koan.Core.storeFloat_keepsAddrs Koan.Core.fieldAddr_keepsAddrs Koan.Core.globalAddr_keepsAddrs Koan.Core.funcAddr_keepsAddrs Koan.Core.memCopy_keepsAddrs Koan.Core.memSet_keepsAddrs (pin := Koan.KeepsAddrs) (fingerprint := "3604754177288944907")
*Theorems: the ops that touch memory keep every address.*
$`\mathsf{alloca}`, the loads and stores of an integer, a pointer and a
float, $`\mathsf{fieldaddr}`, $`\mathsf{globaladdr}`,
$`\mathsf{funcaddr}`, $`\mathsf{memcpy}`, $`\mathsf{memmove}` and
$`\mathsf{memset}` keep the addresses and the count of every memory: each
runs allocations, loads, stores and choices of bits, which keep them, or
keeps the memories.
:::

:::readable Koan.Core.lawfulDialectAddresses (pin := Koan.LawfulDialectAddresses) (pin := Koan.Core.Op.effects) (fingerprint := "17912891171081128948")
*Theorem: the core's declarations cover addresses.* Every core op that
does not declare an allocation in a memory gives no address and counts no
rebuild there: each tied op keeps the memories, each op above keeps every
address and count, $`\mathsf{ptr\_expose}` gives an address only in the
memory where it declares an allocation, and $`\mathsf{ptr\_from\_int}`
counts a call only there.
:::
