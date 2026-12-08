import VersoManual
import Koan.Gpu.WorkGroup
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on work-group allocation, which renders
`Koan.Gpu.WorkGroup` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Work-group allocation: readable blocks" =>

:::moduleDocs (fingerprint := "12992514247581122590")
:::

:::readable Koan.Gpu.Op.memCases Koan.Gpu.allocResult Koan.Gpu.allocAlloc Koan.Gpu.alloc_denote (fingerprint := "16806007612076818383")
*Lemmas: the two kinds of op, and an allocation's run.* A property holds of
every op of `gpu` when it holds of each question and of each allocation. In
the state layer over the set monad, $`\mathsf{alloc}_n~t~c~a` runs as its
allocation in the memory $`\rho(n)`, of the kind $`\mathsf{global}`, with
the pointer it gives as its one result.
:::

:::readable Koan.Gpu.Op.alloc_neverUB Koan.Gpu.Op.alloc_makesNoPoison Koan.Gpu.Op.alloc_writesNot Koan.Gpu.Op.alloc_readsNot Koan.Gpu.Op.alloc_allocatesNot (fingerprint := "10281162942388950239")
*Theorems: an allocation's effects are sound.* At every layout and naming
of `gpu`'s memories, an allocation never ends in UB, gives a pointer, never
poison, writes no unit of any memory, reads none, and allocates in no
memory but $`\rho(n)`, the one it declares.
:::

:::readable Koan.Gpu.Op.alloc_memTotal Koan.Gpu.Op.alloc_memMonotone Koan.Gpu.Op.alloc_memPropagates Koan.Gpu.Op.alloc_memReturnsOnDefined Koan.Gpu.Op.alloc_finitelyMany (fingerprint := "15537456369611345252")
*Theorems: an allocation meets the obligations with memory.* An allocation
has an outcome from any memories. From memories that refine others, it
allocates at the same place, so it gives the same pointer and memories that
refine the others'. It has no operands, so it propagates poison with
memory, and it gives a result from memories inside a call. It has one
outcome from any memories.
:::

:::readable Koan.Gpu.lawfulDialectEffects (fingerprint := "3067642175749270474")
*Theorem: the effect set of `gpu` is sound.* At every work-item, a
question, which declares the empty set, is tied, never ends in UB, makes no
poison on operands with no poison, and, wherever a run names its memories,
writes, reads and allocates in no memory; an allocation does the same,
except that it allocates in the memory it declares; and no op is a
terminator. So the
dialect's declaration of its effects is proved.
:::

:::readable Koan.Gpu.lawfulTotal Koan.Gpu.Op.memMonotone Koan.Gpu.lawfulMonotone Koan.Gpu.lawfulMemPoison Koan.Gpu.memHooksDefault (fingerprint := "4084240549715982336")
*Theorems: `gpu` is lawful with memory.* At every work-item, `gpu` is lawful
in its totality, its monotonicity and its poison with memory: a question by
its tie and what it meets in the set monad, and an allocation by its own
rule. Each op is monotone with memory at every width, valid or not, and a
poison value of a core type is refined by every value of its type.

A call of `gpu` does the default at the places of a signature, wherever a
run names its memories, so its places are total and monotone with memory.
:::
