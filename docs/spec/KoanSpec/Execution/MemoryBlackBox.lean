import VersoManual
import Koan.Execution.MemoryBlackBox
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on calls as black boxes, with memory,
which renders `Koan.Execution.MemoryBlackBox` (ADR-2026-11-05-2012). Each
block explains declarations of that module and pins their fingerprint; the
build fails when the Lean changes under it.
-/

#doc (Manual) "Calls as black boxes, with memory: readable blocks" =>

:::moduleDocs (fingerprint := "11106219541322424339")
:::

:::readable Koan.MemAllowed Koan.MemAllowed.of_someUB Koan.MemAllowed.of_not Koan.MemAllowed.of_step (pin := Koan.SomeUB) (pin := Koan.Ev.addLeft) (fingerprint := "2188656569241328849")
*Definition and theorems: a path allowed by a source.* A source, a run
$`\mathit{src}_N` at each budget $`N` whose returns carry what refines,
_allows_ a path of the target when it hits UB at some budget, or, for a
return of $`a'`, it returns at some budget some $`a \sqsubseteq a'`. A path
that runs out of fuel or is stuck asks nothing here. As for runs in the set
monad
({ref "The-koan-specification--Execution--Returns-and-UB___-followed-back"}[returns and UB, followed back]):
UB at some budget allows every path; and a path that the rest of a run
allows is allowed by the whole, when each way the rest ends at $`N` is a
way the whole ends at $`N_0 + N + 1`, with $`k` more steps left on a
return.
:::

:::readable Koan.Func.memCall_allowed (pin := Koan.Func.memCall) (fingerprint := "18048790369321764984")
*Theorem: leaving a frame keeps what is allowed.* When each path of the
target callee's ops, from $`\mathrm{enter}(S')`, is allowed by the source's
from $`\mathrm{enter}(S)`, each path of the target callee in its frame from
$`S'` is allowed by the source's in its frame from $`S`: a return of
$`(\vec{w}, T)` allowed by $`(\vec{w}_0, T_0)` with
$`T_0 \sqsubseteq T` leaves the frame with
$`\mathrm{exit}(T_0) \sqsubseteq \mathrm{exit}(T)`.
:::

:::readable Koan.Func.memCall_cont (pin := Koan.Ev.addLeft) (fingerprint := "13127722543093444264")
*Theorem: a caller's budget is its callee's plus its rest's.* A caller
whose op, with $`n` steps after its own, calls its callee with $`n'`
steps, whose callee, in its frame, returns $`((\vec{w}, T), k)` at the
budget $`N_1`, and whose rest of ops from $`T` ends at the budget $`N_2`,
ends so at $`N_1 + (n - n') + N_2 + 1`, leaving $`k` more steps; an op
that picks its callee spends $`n - n' = 1` step for its call: with more fuel, the callee
returns the same, with the same memories, and leaves more steps.
:::

:::readable Koan.FuncRuns.BoundedBy Koan.MemBlackBox Koan.MemCallsRefined Koan.MemCallsBounded (pin := Koan.Func.memRunsFrom) (fingerprint := "987428923935503333")
*Definitions: bounded runs, black boxes with memory, and modules whose
calls refine.* Runs $`f` are _bounded_ by the budget $`B` when, on each
input, they diverge, or none of them with $`B` steps or more runs out of
fuel. A _black box with memory_ is a function $`g` of the source module $`M` and a
function $`g'` of the target module $`M'` with the same parameter types,
and the same result types, such that, on arguments $`\vec{v} \sqsubseteq \vec{v}'` and from memories
$`S \sqsubseteq S'`, the observable behaviour of $`g'` in $`M'` from
$`S'` refines that of $`g` in $`M` from $`S`, the memories they end with
included
({ref "The-koan-specification--Memory--Runs-from-given-memories"}[runs from given memories]).

The target module _runs each call with memory as the source does_ when each
symbol names the same function in both, or a black box with memory, the
source declares each symbol that the target declares, for the same types,
and the target can call each symbol that the source can, at the same
types. A
callee runs from the memories its caller reached, so a black box speaks of
runs from every memories, not only from the empty ones. Its _calls are
bounded_ by $`\mathit{bound}` when the runs from given memories of each
function that $`M'` names where $`M` names another are bounded by
$`\mathit{bound}`; the theorems on running out of fuel with memory,
followed back, ask for it, and those for ops of finitely many outcomes do
not.
:::

:::readable Koan.MemCallsRefined.ext Koan.Func.MemCallsAt.source (pin := Koan.Module.func?_none_of_calls) (fingerprint := "1294571187894342089")
*Theorem: a call to a declaration in the target is one in the source, with
memory.* When $`M'` runs each call with memory as $`M` does, a symbol that
names no function of $`M'` and that $`M'` declares for the types of a call
names no function of $`M`, and $`M` declares it for those types too.
A call of the target, on operands and from memories that refine the
source's, is a call of the source to the same symbol on arguments and from
memories that the target's refine, or the source's rule that picks the
callee is UB: when that rule is monotone with memory and the target can
call each symbol that the source can.
:::

:::readable Koan.MemBlackBox.sig Koan.MemBlackBox.target_run Koan.Func.memRunsFrom_run_cast Koan.MemBlackBox.allowed (fingerprint := "11939864700560768042")
*Theorems: a black-box call, allowed.* A call that enters a black box's
target passes arguments of the parameter types of its source. So a path of
the target in its frame that is not stuck is a path of its run from given
memories on those arguments, and a path of a run from given memories on
arguments cast to the parameter types that is not stuck is a path of the
entry block's ops in a frame. A return or
UB of the target in its frame, called on arguments and from memories that
refine the source's, is allowed by the source's callee in its frame, which
starts: the black box's refinement gives a return of the source with values
and memories that the target's refine, or UB at some budget.
:::
