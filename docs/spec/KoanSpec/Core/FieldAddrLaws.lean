import VersoManual
import Koan.Core.FieldAddrLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on field address obligations, which
renders `Koan.Core.FieldAddrLaws` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Field address obligations: readable blocks" =>

:::moduleDocs (fingerprint := "3317374497995872253")
:::

:::readable Koan.Core.fieldAddr_denote Koan.Core.fieldAddr_ownRuleHas (pin := Koan.Core.memDenoteAt) (pin := Koan.Core.fieldAddrResult) (fingerprint := "11077595025787366384")
*Theorems: $`\mathsf{fieldaddr}` with memory.* In the
{ref "The-koan-specification--Memory--The-state-layer"}[state layer] over
the set monad, at every layout, naming and record $`L` of the items a run
gives, the meaning of $`\mathsf{fieldaddr}~s~j~N~w` is its result in the
layout $`L(s)`, a computation of the set monad run in the layer: it keeps
the memories. So what it runs has every property that each such
computation has.
:::

:::readable Koan.Core.fieldAddr_writesNot Koan.Core.fieldAddr_readsNot Koan.Core.fieldAddr_allocatesNot Koan.Core.fieldAddr_ignoresMemory Koan.Core.fieldAddr_finitelyMany (pin := Koan.WritesNot) (pin := Koan.ReadsNot) (pin := Koan.AllocatesNot) (pin := Koan.IgnoresMemory) (pin := Koan.FinitelyMany) (fingerprint := "950855026938504287")
*Theorems: $`\mathsf{fieldaddr}` touches no memory.* By its own rule,
$`\mathsf{fieldaddr}` writes no unit of any memory, reads none, allocates
in none, ends with the memories it started with and the same result from
any others, and has one outcome from any memories.
:::

:::readable Koan.Core.fieldAddrResult_poison Koan.Core.fieldAddrResult_defined Koan.Core.fieldAddrResult_isRefinedBy (pin := Koan.Core.fieldAddrValue) (pin := Koan.Core.elemAddrValue) (fingerprint := "12753246106566083738")
*Theorems: the result of $`\mathsf{fieldaddr}` is strict and keeps
refinement.* A poison operand gives a poison pointer, a pointer and an
index that are not poison give a pointer, and on operands that refine
others the result refines the other's: poison is refined by every pointer,
and a pointer or an integer only by itself.
:::

:::readable Koan.Core.fieldAddr_neverUB Koan.Core.fieldAddr_makesNoPoison Koan.Core.fieldAddr_memTotal Koan.Core.fieldAddr_memMonotone (pin := Koan.NeverUB) (pin := Koan.MakesNoPoison) (pin := Koan.MemTotal) (pin := Koan.MemMonotone) (fingerprint := "16764850748306279610")
*Theorems: $`\mathsf{fieldaddr}` is pure, total and monotone with memory.*
For every symbol, field, memory and index width, and every record of
items, $`\mathsf{fieldaddr}` never ends in UB, gives a pointer on operands
that are not poison, has an outcome from any memories, and is
{ref "The-koan-specification--Memory--Monotonicity-with-memory"}[monotone with memory].
None of these asks anything of the record: a layout or field it does not
give moves the pointer by 0.
:::

:::readable Koan.Core.fieldAddr_memPropagates Koan.Core.fieldAddrZero Koan.Core.fieldAddr_memReturnsOnDefined (pin := Koan.MemPropagatesPoison) (pin := Koan.MemReturnsOnDefined) (fingerprint := "7905078431158974691")
*Theorems: $`\mathsf{fieldaddr}` propagates poison with memory.* A poison
operand gives a poison pointer, and it is never UB, so it meets both
poison clauses with memory. On the pointer with no provenance at offset 0,
and the index 0 when it takes one, it returns a result from memories
inside a call.
:::
