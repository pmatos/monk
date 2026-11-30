import VersoManual
import Koan.Core.MemCopyPoison
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the copy and move poison
obligations, which renders `Koan.Core.MemCopyPoison`
(ADR-2026-11-05-2012). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Copy and move poison obligations: readable blocks" =>

:::moduleDocs (fingerprint := "7458319039205879247")
:::

:::readable Koan.Core.fillPtr Koan.Core.copyUnits_ub_of_noProv Koan.Core.copyStep_ub_of_noProv Koan.Core.copyLenRule_ub_fill (pin := Koan.Core.copyLenRule) (pin := Koan.copyUnits) (fingerprint := "15257812379958941513")
*Theorems: a poison pointer is filled by one with no provenance.* Let
$`\mathrm{fill}(p)` be $`p` for a pointer and the pointer with no
provenance and offset 0 for poison. A copy of units through a pointer with
no provenance, the destination or the source, is UB from any memories.
So, for a length other than 0, the rule's step after the poison check is
UB through such a pointer, by the overlap check or by the copy of units.
Hence wherever the rule of a defined length is UB from the memories
$`S`, it is UB from $`S` on $`\mathrm{fill}(p)` and $`\mathrm{fill}(q)`.
:::

:::readable Koan.Core.memCopy_makesNoPoison Koan.Core.memCopy_memPropagates Koan.Core.memCopy_memReturnsOnDefined (pin := Koan.MakesNoPoison) (pin := Koan.MemPropagatesPoison) (pin := Koan.MemReturnsOnDefined) (fingerprint := "15761556837220082874")
*Theorems: a copy or a move propagates poison.* $`\mathsf{memCopy}_N~k~o~W`
gives no result, so it makes no poison, and a poison operand gives no
poison result. It meets the
{ref "The-koan-specification--Memory--Poison-obligations-with-memory"}[poison obligations with memory]:
where it is UB from $`S` on a poison operand, it is UB from $`S` on the
defined operands that put the chosen length in place of a poison length
and $`\mathrm{fill}` of each poison pointer. And on the defined operands
of two pointers with no provenance and a length of 0 it returns, from
memories inside a call.
:::
