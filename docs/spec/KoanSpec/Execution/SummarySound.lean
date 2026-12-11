import VersoManual
import Koan.Execution.SummarySound
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on sound function summaries, which
renders `Koan.Execution.SummarySound` (ADR-2026-11-05-2012). Each block
explains declarations of that module and pins their fingerprint; the build
fails when the Lean changes under it.
-/

#doc (Manual) "Function summaries are sound: readable blocks" =>

:::moduleDocs (fingerprint := "16791632015430849933")
:::

:::readable Koan.Module.summary_neverUB Koan.Module.summary_noPoison (pin := Koan.LawfulDialectEffects) (pin := Koan.Func.memRuns) (fingerprint := "9373357935075727480")
*Theorems: function summaries are sound.* Let the dialect be lawful in
its effects, every function of the module $`M` valid, and $`s` name the
function $`f` of $`M`. Wherever a run names the dialect's memories, with
any layout entries, for every budget of fuel, of the
{ref "The-koan-specification--Memory--Runs-with-memory"}[runs with memory]
of $`f`:

* if $`\mathsf{mayUB} \notin \mathrm{sum}_M(s)`, no run of $`f` ends in
  UB;
* if $`\mathsf{mayPoison} \notin \mathrm{sum}_M(s)`, a run of $`f` on
  arguments with no poison returns no poison.

The obligations of a dialect lawful in its effects speak of each op's
semantics with memory, so they give the hypotheses of the previous
theorems, and no semantics in the set monad is asked for: an op that
touches memory is covered too. A pass may rely on a summary as it relies
on an op's effects (ADR-2026-11-09-1541).
:::

:::readable Koan.Module.summary_neverUB_from Koan.Module.summary_noPoison_from (pin := Koan.Func.memRunsFrom) (fingerprint := "12306081090399207819")
*Theorems: function summaries are sound from given memories.* Under the
hypotheses of the previous theorems, the same holds of the
{ref "The-koan-specification--Memory--Runs-from-given-memories"}[runs of $`f` from given memories],
from any memories $`S`: if $`\mathsf{mayUB} \notin \mathrm{sum}_M(s)`, no
run ends in UB, and if $`\mathsf{mayPoison} \notin \mathrm{sum}_M(s)`, a
run on arguments with no poison returns no poison. A call runs its callee
so, from the memories its caller reached, so a pass may rely on a callee's
summary at each call.
:::
