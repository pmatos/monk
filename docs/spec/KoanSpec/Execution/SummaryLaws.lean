import VersoManual
import Koan.Execution.SummaryLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on joins and the walk, which renders
`Koan.Execution.SummaryLaws` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Joins and the walk: readable blocks" =>

:::moduleDocs (fingerprint := "17326840570488226315")
:::

:::readable Koan.MemSet.Sub.refl Koan.Effects.le_refl Koan.Effects.le_trans Koan.Effects.empty_le Koan.Effects.le_all (fingerprint := "13072775289560013002")
*Theorems: below is a preorder with a least and a greatest set.* Every set
of memories and every effect set is below itself; if $`e \le e'` and
$`e' \le e''`, then $`e \le e''`; and
$`\emptyset \le e \le \top_{\mathit{eff}}` for every effect set $`e`.
:::

:::readable Koan.Effects.callerView_le Koan.Effects.callerView_mono Koan.Effects.le_callerView (fingerprint := "5360138925444319138")
*Theorems: what a caller sees.* $`\mathrm{caller}(e) \le e`; if
$`e \le e'`, then $`\mathrm{caller}(e) \le \mathrm{caller}(e')`; and a
set without $`\mathsf{control}` below $`e'` is below
$`\mathrm{caller}(e')`.
:::

:::readable Koan.MemSet.has_join Koan.Effects.le_join_left Koan.Effects.le_join_right Koan.Effects.join_le Koan.Effects.callerView_join_le (fingerprint := "6454807802698739068")
*Theorems: the join is the least set above both.* The join of two sets
of memories holds a memory exactly when either does. $`e \le e \sqcup e'`
and $`e' \le e \sqcup e'`; if $`e \le c` and $`e' \le c`, then
$`e \sqcup e' \le c`; and if $`\mathrm{caller}(e) \le c` and
$`\mathrm{caller}(e') \le c`, then $`\mathrm{caller}(e \sqcup e') \le c`.
:::

:::readable Koan.Effects.foldl_join Koan.Effects.le_joinAll Koan.Effects.joinAll_le (fingerprint := "4186766426480940056")
*Theorems: the join of a list.* A join from the left from $`i` is above
$`i` and above each set it joins, and below every set above them all. So
each $`e_j \le \bigsqcup_i e_i`, and if every $`e_i \le c`, then
$`\bigsqcup_i e_i \le c`.
:::

:::readable Koan.SymbolTable.mem_callees (fingerprint := "13278953439831622682")
*Theorem: the callees of a function.* $`c` is a callee of $`f` in $`t`
exactly when $`c` names a function of $`t` and some op of $`f`, at any
depth, calls $`c`.
:::

:::readable Koan.SymbolTable.mem_reach (fingerprint := "10830068443380901127")
*Theorem: the walk reaches its work.* Every symbol of $`S`, and every
symbol of $`W` that names a function of $`t`, is in
$`\mathrm{reach}_t(W, S)`.
:::

:::readable Koan.SymbolTable.reach_closed (fingerprint := "1486527240125510732")
*Theorem: what the walk reaches is closed under calls.* If every callee
of the function of each symbol of $`S` is in $`S` or $`W`, then every
callee of the function of each symbol of $`\mathrm{reach}_t(W, S)` is in
it too. In particular, $`\mathrm{reach}_t([s], [])` holds every callee of
each function it holds.
:::

:::readable Koan.SymbolTable.reach_sub (fingerprint := "11183696565585439105")
*Theorem: the walk reaches nothing more.* If a set of symbols $`C` holds
$`S` and $`W`, and every callee of the function of each symbol of $`C`,
then $`C` holds $`\mathrm{reach}_t(W, S)`.
:::
