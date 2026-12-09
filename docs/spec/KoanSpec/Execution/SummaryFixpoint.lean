import VersoManual
import Koan.Execution.SummaryFixpoint
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the least fixpoint of the calls,
which renders `Koan.Execution.SummaryFixpoint` (ADR-2026-11-05-2012). Each
block explains declarations of that module and pins their fingerprint; the
build fails when the Lean changes under it.
-/

#doc (Manual) "The summary is the least fixpoint: readable blocks" =>

:::moduleDocs (fingerprint := "6653044414739767912")
:::

:::readable Koan.SymbolTable.Closed (fingerprint := "5702643085557791263")
*Definition: an assignment closed under calls.* An assignment $`T` of an
effect set to each symbol is _closed_ under the calls of a table $`t`
when, for each symbol $`s` that names a function $`f` of $`t` and each op
$`o` of $`f` at any depth:

* $`\mathrm{own}_t(o) \le T(s)`;
* if $`o` calls a function $`c` of $`t`, then $`T(c) \le T(s)`$;
* the effects at the places of $`f`$'s signature are below $`T(s)`$.

The summary of each function is a solution of these inequalities, and the
least one.
:::

:::readable Koan.SymbolTable.funcOwn_le Koan.SymbolTable.summary_le (fingerprint := "1369562269742465512")
*Theorems: the summary is below every closed assignment.* If $`T` is
closed, then $`\mathrm{own}_t(f) \le T(s)` for the function $`f` that
$`s` names, and $`\mathrm{sum}_t(s) \le T(s)` for every symbol $`s`:
every function that $`s` reaches has its set below $`T(s)`, since the
symbols whose set is below $`T(s)` are closed under calls.
:::

:::readable Koan.SymbolTable.funcOwn_le_summary Koan.SymbolTable.reach_of_callee Koan.SymbolTable.summary_le_of_callee Koan.SymbolTable.summary_closed (fingerprint := "10556680300924013763")
*Theorems: the summary is closed.* What a caller sees of a function's own
ops is below its summary, since a function reaches itself. What a callee
of $`f` reaches, $`f` reaches, so the summary of a callee of $`f` is below
the summary of $`f`. So $`\mathrm{sum}_t` is closed under the calls of $`t`, and
with the theorem above it is the least closed assignment: the least
fixpoint of the calls, recursion included.
:::

:::readable Koan.SymbolTable.opOwn_le Koan.SymbolTable.summary_control (fingerprint := "10785365996416832665")
*Theorems: a summary has no control.* What a caller sees of an op is
below $`\mathrm{caller}(\top_{\mathit{eff}})`, and so is every summary:
$`\mathsf{control} \notin \mathrm{sum}_t(s)`. A call is not a
terminator, whatever its callee's ops are.
:::

:::readable Koan.SymbolTable.effects_le_opOwn Koan.SymbolTable.effects_le_summary Koan.SymbolTable.opEffects_le_summary (fingerprint := "12138239590957291302")
*Theorems: a call carries its callee's effects.* What a caller sees of an
op is at least what it sees of the op's own effects. For each op $`o` of the
function that $`s` names, at any depth,
$`\mathrm{caller}(\mathrm{eff}(o)) \le \mathrm{sum}_t(s)` and
$`\mathrm{caller}(\mathrm{eff}_t(o)) \le \mathrm{sum}_t(s)`: the effects
of an op in place, its callee's summary included, are below its
function's summary, but for control.
:::

:::readable Koan.SymbolTable.all_le_opOwn_of_declaration (fingerprint := "4237430937539001145")
*Theorem.* For a direct call resolved to an external declaration, every caller-visible effect belongs to the contribution of the call. Previously escaped allocations can be read or written on a call with no pointer operands, the world can allocate in any memory, and callbacks can reach internal globals. The summary of each caller includes this contribution.
:::

:::readable Koan.SymbolTable.all_le_opOwn Koan.SymbolTable.opOwn_picked (fingerprint := "3302753384260795138")
*Theorems: what a caller sees of an op that picks its callee.* What a
caller sees of an op that picks its callee is at least every effect but
control: its callee is unknown (ADR-2026-11-09-1541). So it may be UB and
may give poison.
:::

:::readable Koan.Effects.Le.mayUB_false Koan.Effects.Le.mayPoison_false (pin := Koan.Effects.Le) (fingerprint := "16333796989381171005")
*Theorems: a smaller set leaves out what a larger one leaves out.* If
$`a \le b` and $`b` leaves out may-UB, so does $`a`; and likewise for may
produce poison.
:::

:::readable Koan.SymbolTable.not_picked_of_mayUB Koan.SymbolTable.not_picked_of_mayPoison (fingerprint := "13015196055909687572")
*Theorems: a summary that leaves out may-UB or may produce poison rules out
a picked callee.* A function of the table whose summary leaves out may-UB,
or may produce poison, has no op, at any depth, that picks its callee.
:::
