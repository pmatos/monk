import VersoManual
import Koan.Core.FuncAddrLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on function address obligations, which
renders `Koan.Core.FuncAddrLaws` (ADR-2026-11-05-2012). Each block
explains declarations of that module and pins their fingerprint; the build
fails when the Lean changes under it.
-/

#doc (Manual) "Function address obligations: readable blocks" =>

:::moduleDocs (fingerprint := "9666819397759801515")
:::

:::readable Koan.Core.funcAddr_denote Koan.Core.funcAddr_ownRuleHas (pin := Koan.Core.memDenoteAt) (pin := Koan.Core.funcAddrResult) (fingerprint := "12627459752194011755")
*Theorems: $`\mathsf{funcaddr}` with memory.* In the
{ref "The-koan-specification--Memory--The-state-layer"}[state layer] over
the set monad, at every layout, naming and record $`L` of the items a run
gives, the meaning of $`\mathsf{funcaddr}~f~N` is its result where $`L`
places $`f`, including preceding starts under any number that names the same memory,
a computation of the set monad run in the layer: it keeps the
memories. So what it runs has every property that each such computation
has.
:::

:::readable Koan.Core.funcAddr_writesNot Koan.Core.funcAddr_readsNot Koan.Core.funcAddr_allocatesNot Koan.Core.funcAddr_ignoresMemory Koan.Core.funcAddr_finitelyMany (pin := Koan.WritesNot) (pin := Koan.ReadsNot) (pin := Koan.AllocatesNot) (pin := Koan.IgnoresMemory) (pin := Koan.FinitelyMany) (fingerprint := "11896306878713340053")
*Theorems: $`\mathsf{funcaddr}` touches no memory.* By its own rule,
$`\mathsf{funcaddr}` writes no unit of any memory, reads none, allocates
in none, ends with the memories it started with and the same result from
any others, and has one outcome from any memories.
:::

:::readable Koan.Core.funcAddrResult_defined Koan.Core.funcAddr_neverUB Koan.Core.funcAddr_makesNoPoison Koan.Core.funcAddr_memTotal Koan.Core.funcAddr_memMonotone (pin := Koan.Core.funcAddrValue) (pin := Koan.NeverUB) (pin := Koan.MakesNoPoison) (pin := Koan.MemTotal) (pin := Koan.MemMonotone) (fingerprint := "18161238810250282809")
*Theorems: $`\mathsf{funcaddr}` is pure, total and monotone with
memory.* For every symbol and memory, and every record of items, the
result of $`\mathsf{funcaddr}` is a pointer, never poison; it never ends
in UB, has an outcome from any memories, and is
{ref "The-koan-specification--Memory--Monotonicity-with-memory"}[monotone with memory]:
it takes no operands, so it gives the same pointer from memories that
refine others. None of these asks anything of the record: a function it
does not place, or a result of a memory other than 0, gives the pointer
with no provenance.
:::

:::readable Koan.Core.funcAddr_memPropagates Koan.Core.funcAddrNoArgs Koan.Core.funcAddr_memReturnsOnDefined (pin := Koan.MemPropagatesPoison) (pin := Koan.MemReturnsOnDefined) (fingerprint := "1196458901961351041")
*Theorems: $`\mathsf{funcaddr}` propagates poison with memory.* It has no
operand that could be poison, and it is never UB, so it meets both poison
clauses with memory. On its empty operand vector it returns a result from
memories inside a call.
:::
