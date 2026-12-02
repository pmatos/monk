import VersoManual
import Koan.Execution.AddressObligations
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on addresses and the declared allocation, which
renders `Koan.Execution.AddressObligations` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Addresses and the declared allocation: readable blocks" =>

:::moduleDocs (fingerprint := "4514780087076800482")
:::

:::readable Koan.KeepsAddrs Koan.keepsAddrs_lift Koan.KeepsAddrs.map Koan.KeepsAddrs.bind Koan.KeepsAddrs.chooseBind (pin := Koan.ExposesNot) (pin := Koan.RebuildsNot) (fingerprint := "6915036872295142145")
*Definition and lemmas: keeping addresses and the count.* A computation
keeps the addresses and the count of the memory $`x` when it gives no
allocation of $`x` an address and counts no integer turned back into a
pointer of $`x`. A computation with no memory keeps them, and mapping the
results, sequencing and a choice of bits keep them.
:::

:::readable Koan.alloc_keepsAddrs Koan.load_keepsAddrs Koan.store_keepsAddrs (pin := Koan.MonadMemory) (fingerprint := "7491023044785282228")
*Lemmas: allocating, loading and storing keep them.* An allocation, a load
and a store keep the addresses and the count of every memory.
:::

:::readable Koan.LawfulDialectAddresses (pin := Koan.OwnRuleHas) (pin := Koan.ExposesNot) (pin := Koan.RebuildsNot) (fingerprint := "13561885180061635412")
*Definition: declarations that cover addresses.* A dialect's allocation
declarations cover addresses and rebuilds when every valid op that runs by
its own rule, a terminator or an op with no callee, wherever a run names
the dialect's memories, gives no allocation of a memory $`x` an address and
counts no integer turned back into a pointer of $`x`, for every $`x` in
which it does not declare an allocation. Exposing counts as allocating in
its memory (the human's ruling of 2026-11-20 on pmatos/funk#232, question B), and
so does the count (the human's ruling of 2026-11-21 on pmatos/funk#232).
:::

:::readable Koan.OwnRuleHas.addrs Koan.OwnRuleHas.keeps Koan.LawfulDialectAddresses.ofKeeps (fingerprint := "3522774975046974347")
*Lemmas: meeting the obligations.* An op whose own rule keeps the
addresses and the count of $`x` gives no address and counts no rebuild
there, and conversely. A dialect meets both obligations when each valid op
keeps the addresses and the count of each memory where it does not declare
an allocation.
:::
