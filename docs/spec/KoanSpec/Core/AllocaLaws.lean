import VersoManual
import Koan.Core.AllocaLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the stack allocation obligations,
which renders `Koan.Core.AllocaLaws` (ADR-2026-11-05-2012). Each block
explains declarations of that module and pins their fingerprint; the build
fails when the Lean changes under it.
-/

#doc (Manual) "Stack allocation obligations: readable blocks" =>

:::moduleDocs (fingerprint := "10113574084833052145")
:::

:::readable Koan.Core.Op.memCases Koan.Core.Op.touchesMemory_false_of_denote Koan.Core.Op.readsItems_false_of_denote (pin := Koan.Core.Op.touchesMemory) (pin := Koan.Core.Op.readsItems) (fingerprint := "12041048836691118209")
*Theorems: the core ops, split by memory.* A property holds of every core
op that does not pick its callee when it holds of each op that touches no
memory and reads no item of
the run, of every $`\mathsf{alloca}`, of every $`\mathsf{load}` and every
$`\mathsf{store}` of an integer, of a pointer or of a float, of every
$`\mathsf{memcpy}` and $`\mathsf{memmove}` (`memCopy` in the Lean), and
of every $`\mathsf{memset}` (`memSet`), and of every
$`\mathsf{ptr\_expose}` and $`\mathsf{ptr\_from\_int}` (`ptrExpose` and
`ptrFromInt`), the core ops that touch memory, and of every
$`\mathsf{fieldaddr}`, every $`\mathsf{globaladdr}` and every
$`\mathsf{funcaddr}`, the core ops that read an item.
So the core dialect meets an obligation with memory op by op: an op that
touches no memory and reads no item by its
{ref "The-koan-specification--Memory--The-core___s-rules-with-memory"}[tie]
to the set monad, and $`\mathsf{alloca}`, each load and store,
$`\mathsf{fieldaddr}`, $`\mathsf{globaladdr}`, $`\mathsf{funcaddr}`, each copy and move, each
fill and each turn of a pointer into an integer or back by its own rule.
A core op with an outcome in the set monad touches no memory and reads no
item, since $`\mathsf{alloca}`, the loads and stores,
$`\mathsf{fieldaddr}`, $`\mathsf{globaladdr}`, $`\mathsf{funcaddr}`, the copies and moves, the
fills, $`\mathsf{ptr\_expose}`, $`\mathsf{ptr\_from\_int}` and the
indirect calls, in place or as tail calls, have none there.
:::

:::readable Koan.Core.allocaResult Koan.Core.allocaAlloc Koan.Core.alloca_denote (pin := Koan.Core.allocaRule) (pin := Koan.Core.memDenoteAt) (fingerprint := "13773845282320570006")
*Definitions and theorem: $`\mathsf{alloca}` with memory.* In the
{ref "The-koan-specification--Memory--The-state-layer"}[state layer] over
the set monad, at the layout entries $`\ell` and naming $`\rho`, the
meaning of $`\mathsf{alloca}_N~k~t~c~a` on its empty operand vector is
its
{ref "The-koan-specification--Memory--Stack-allocation-rules"}[rule]: the
allocation of its units in the memory $`\rho(N)`, with its alignment,
whose pointer $`q` it gives as the one result $`[q]`.
:::

:::readable Koan.Core.alloca_neverUB Koan.Core.alloca_makesNoPoison (pin := Koan.NeverUB) (pin := Koan.MakesNoPoison) (fingerprint := "10572686658624303717")
*Theorems: $`\mathsf{alloca}` is never UB, and gives no poison.* For
every kind, type, count, alignment and memory, $`\mathsf{alloca}` meets
two of the
{ref "The-koan-specification--Execution--Effect-obligations"}[effect obligations]
with memory: it never ends in UB, from any memories, since
{ref "The-koan-specification--Memory--Allocation-in-the-state-layer"}[an allocation]
never does, and its result, a pointer, is never poison.
:::

:::readable Koan.Core.alloca_writesNot Koan.Core.alloca_readsNot Koan.Core.alloca_allocatesNot (pin := Koan.OwnRuleHas) (pin := Koan.WritesNot) (pin := Koan.ReadsNot) (pin := Koan.AllocatesNot) (fingerprint := "12076797306322883404")
*Theorems: $`\mathsf{alloca}` touches memory only by allocating where it
declares.* At every layout $`\ell` and naming $`\rho`, and for every memory
$`y` of the run, $`\mathsf{alloca}_N` by its own rule writes no unit of
$`y` and does not read $`y`. It allocates in no memory $`y` that its
{ref "The-koan-specification--Execution--Effect-sets"}[effect set],
$`\mathsf{allocates}(N)`, named through $`\rho`, leaves out: every
$`y \ne \rho(N)`. Each follows from the
{ref "The-koan-specification--Memory--Allocation-in-the-state-layer"}[allocation's]
own obligation, through the law that mapping a computation's results keeps
it.
:::

:::readable Koan.Core.alloca_memTotal Koan.Core.alloca_memMonotone Koan.Core.alloca_finitelyMany (pin := Koan.MemTotal) (pin := Koan.MemMonotone) (pin := Koan.FinitelyMany) (fingerprint := "18035980129130168128")
*Theorems: $`\mathsf{alloca}` is total and monotone with memory, with one
outcome.* $`\mathsf{alloca}` is
{ref "The-koan-specification--Memory--Totality-with-memory"}[total with memory]:
it has an outcome from any memories. It is
{ref "The-koan-specification--Memory--Monotonicity-with-memory"}[monotone with memory]:
from memories that refine others it gives the same pointer, which refines
itself, and memories that refine the others'. And it has
{ref "The-koan-specification--Memory--Ops-of-finitely-many-outcomes"}[finitely many outcomes],
one from any memories.
:::

:::readable Koan.Core.alloca_memPropagates Koan.Core.alloca_memReturnsOnDefined (pin := Koan.MemPropagatesPoison) (pin := Koan.MemReturnsOnDefined) (fingerprint := "14867299426212185188")
*Theorems: $`\mathsf{alloca}` meets the poison obligations with memory.*
$`\mathsf{alloca}` has no operands, so no operand is poison, and the
{ref "The-koan-specification--Memory--Poison-obligations-with-memory"}[obligations]
that a poison operand gives poison, or UB by the op's own rules, hold with
nothing to show. And it returns a result on its operand vector with no
poison, the empty one, from memories inside a call: from the empty memories
with one frame entered, it allocates and gives the pointer.
:::

:::readable Koan.Core.Op.notPicked_of_own (fingerprint := "11480752313149588666")
An operation without a callee has no indirect selection rule.
:::
