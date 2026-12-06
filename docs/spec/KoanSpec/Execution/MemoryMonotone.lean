import VersoManual
import Koan.Execution.MemoryMonotone
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on runs with memory at every budget,
which renders `Koan.Execution.MemoryMonotone` (ADR-2026-11-05-2012). Each
block explains declarations of that module and pins their fingerprint; the
build fails when the Lean changes under it.
-/

#doc (Manual) "Runs with memory at every budget: readable blocks" =>

:::moduleDocs (fingerprint := "16345443536892144972")
:::

:::readable Koan.Result.mapVal Koan.SetM.run_map Koan.LeavesAtMost.mapVal Koan.Ahead.mapVal (fingerprint := "14788403965568741238")
*Definition and theorems: mapping what a run returns.* $`\mathrm{mapVal}_F`
maps the value that a return carries by $`F` and keeps the steps it leaves,
and keeps $`\mathsf{fuel\_exhausted}` as it is. A path of $`f \mathbin{<\$>} s` ends with $`f(a)` for a result $`a` of
$`s`, or where $`s` ends with an error or UB. Mapping keeps a bound on the
steps a run leaves, and keeps one run
{ref "The-koan-specification--Execution--The-runs-of-a-function___-and-fuel-monotonicity"}[ahead]
of another.
:::

:::readable Koan.fromState_bind_result Koan.runFrom_inFrame Koan.Ahead.bindCall Koan.runFrom_inTail (fingerprint := "7072945577852488206")
*Theorems: a call, from given memories.* A run of ops in a call's frame,
from $`S`, runs from $`\mathrm{enter}(S)`, and each of its returns leaves
the frame, $`\mathrm{exit}(S')`. A call followed by what its caller does
with the result is ahead with $`j` more steps of fuel, from the same
memories, when its callee is ahead from any memories and so is what the
caller does with a return that leaves $`j` more steps, from the memories
that return ends with. A callee that runs out of fuel ends its caller so.
A tail call's callee, from $`S`, runs from $`\mathrm{enter}(\mathrm{exit}(S))`,
and leaves its own frame and enters an empty one on each return.
:::

:::readable Koan.Func.runOps_memLeft_le Koan.Func.runOps_memAhead (pin := Koan.LeavesAtMost) (pin := Koan.Ahead) (fingerprint := "9003065974954062200")
*Theorems: a run of ops with memory at two budgets.* For every dialect
whose ops have a semantics in the state layer, whatever they do to the
memories, from every memories $`S`: a run of ops with $`n` steps of fuel
leaves at most $`n`, and the run with $`n + j` steps is ahead of it by
$`j`. Each of the smaller run's returns, with the memories it ends with, is
one of the larger run's that leaves $`j` more steps; each return of the
larger is one of the smaller that leaves $`j` fewer steps and ends with the
same memories, unless the smaller can run out of fuel; and the two hit the
same UB. The proof is the one for runs in the set monad, by induction on
the budget, each step from the memories that the step before it ended
with; a call enters a frame from the same memories in both runs.
:::

:::readable Koan.Result.finish Koan.Ahead.finish_up Koan.Ahead.finish_down (fingerprint := "4150253311640366389")
*Definition and theorems: what a function does with its ops' run.* A
function returns what its entry block's ops return, mapped, and runs out of
fuel when they do. When the ops with more fuel are ahead, each return or
UB of the smaller run is one of the larger, and each of the larger is one
of the smaller, unless the smaller can run out of fuel.
:::

:::readable Koan.fromState_fst Koan.Func.run_of_enter Koan.Func.fromState_run_stuck Koan.Func.run_fromState Koan.Func.run_fromState_stuck (fingerprint := "8369736915204035836")
*Theorems: the run of a function with memory.* What a computation of the
layer may end with from $`S`, without the memories it ends with, is what
it ends with read from $`S`, without them. A function that starts runs its
entry block's ops in a frame, and returns the values they return; one that
cannot start is stuck there, on every path of its run from $`S`. So a
function's run with memory from $`S`, when it starts, is its entry block's
ops run from $`\mathrm{enter}(S)`, finished; when it cannot start, every
path of it is stuck there.
:::

:::readable Koan.Func.memRuns_fuelMonotone (pin := Koan.FuelMonotone) (fingerprint := "6212571957646112837")
*Theorem: runs with memory are fuel-monotone.* For every function of every
module of every dialect, wherever a run names its memories, on every
argument vector, its
{ref "The-koan-specification--Memory--Runs-with-memory"}[runs with memory]
are fuel-monotone, calls included, whatever its ops do to the memories:
more fuel never changes how a run with memory that returns or hits UB
ends.
:::
