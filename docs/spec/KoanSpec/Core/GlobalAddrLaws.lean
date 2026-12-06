import VersoManual
import Koan.Core.GlobalAddrLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on global address obligations, which
renders `Koan.Core.GlobalAddrLaws` (ADR-2026-11-05-2012). Each block
explains declarations of that module and pins their fingerprint; the build
fails when the Lean changes under it.
-/

#doc (Manual) "Global address obligations: readable blocks" =>

:::moduleDocs (fingerprint := "14478541725478596416")
:::

:::readable Koan.Core.globalAddr_denote Koan.Core.globalAddr_ownRuleHas (pin := Koan.Core.memDenoteAt) (pin := Koan.Core.globalAddrResult) (fingerprint := "11318317501242818525")
*Theorems: $`\mathsf{globaladdr}` with memory.* In the
{ref "The-koan-specification--Memory--The-state-layer"}[state layer] over
the set monad, at every layout, naming and record $`L` of the items a run
gives, the meaning of $`\mathsf{globaladdr}~s~N` is its result where $`L`
places $`s`, including preceding starts under any number that names the same memory,
a computation of the set monad run in the layer: it keeps the
memories. So what it runs has every property that each such computation
has.
:::

:::readable Koan.Core.globalAddr_writesNot Koan.Core.globalAddr_readsNot Koan.Core.globalAddr_allocatesNot Koan.Core.globalAddr_ignoresMemory Koan.Core.globalAddr_finitelyMany (pin := Koan.WritesNot) (pin := Koan.ReadsNot) (pin := Koan.AllocatesNot) (pin := Koan.IgnoresMemory) (pin := Koan.FinitelyMany) (fingerprint := "10660767622154467477")
*Theorems: $`\mathsf{globaladdr}` touches no memory.* By its own rule,
$`\mathsf{globaladdr}` writes no unit of any memory, reads none, allocates
in none, ends with the memories it started with and the same result from
any others, and has one outcome from any memories.
:::

:::readable Koan.Core.globalAddrResult_defined Koan.Core.globalAddr_neverUB Koan.Core.globalAddr_makesNoPoison Koan.Core.globalAddr_memTotal Koan.Core.globalAddr_memMonotone (pin := Koan.Core.globalAddrValue) (pin := Koan.NeverUB) (pin := Koan.MakesNoPoison) (pin := Koan.MemTotal) (pin := Koan.MemMonotone) (fingerprint := "16540711365467110839")
*Theorems: $`\mathsf{globaladdr}` is pure, total and monotone with
memory.* For every symbol and memory, and every record of items, the
result of $`\mathsf{globaladdr}` is a pointer, never poison; it never ends
in UB, has an outcome from any memories, and is
{ref "The-koan-specification--Memory--Monotonicity-with-memory"}[monotone with memory]:
it takes no operands, so it gives the same pointer from memories that
refine others. None of these asks anything of the record: a global it
does not place, or places in another memory, gives the pointer with no
provenance.
:::

:::readable Koan.Core.globalAddr_memPropagates Koan.Core.globalAddrNoArgs Koan.Core.globalAddr_memReturnsOnDefined (pin := Koan.MemPropagatesPoison) (pin := Koan.MemReturnsOnDefined) (fingerprint := "17236493979907091523")
*Theorems: $`\mathsf{globaladdr}` propagates poison with memory.* It has no
operand that could be poison, and it is never UB, so it meets both poison
clauses with memory. On its empty operand vector it returns a result from
memories inside a call.
:::
