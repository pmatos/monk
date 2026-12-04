import VersoManual
import Koan.Execution.MemoryCalls
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on runs from given memories, which
renders `Koan.Execution.MemoryCalls` (ADR-2026-11-05-2012). Each block
explains declarations of that module and pins their fingerprint; the build
fails when the Lean changes under it.
-/

#doc (Manual) "Runs from given memories: readable blocks" =>

:::moduleDocs (fingerprint := "8387019545134816129")
:::

:::readable Koan.Result.withMem Koan.Result.finish_id_run (pin := Koan.Result.finish) (pin := Koan.Ev.dropLeft) (fingerprint := "6920327483227784948")
*Definition and theorem: a run's end, with its memories.* A way a
function's run ends, read with the memories it ends with, carries them on a
return, and shows none when it runs out of fuel. A path of a run of ops,
finished, is a path of the run without the steps it leaves.
:::

:::readable Koan.Func.memCall_eq Koan.Func.memCall_ahead Koan.Func.memCall_left_le Koan.Func.memOps_exhausted_down (pin := Koan.Ahead) (pin := Koan.LeavesAtMost) (fingerprint := "2043625446729837880")
*Theorems: a run in a call's frame, at every budget.* A run in a call's
frame from $`S` is the run of its ops from $`\mathrm{enter}(S)`, each
return $`((\vec{w}, T), k)` leaving the frame as
$`((\vec{w}, \mathrm{exit}(T)), k)`. So, as the run of its ops, it gives
back at most the fuel it was given, and with $`j` more steps of fuel it is
ahead of the run with fewer. A run with memory that runs out of fuel with
$`j` more steps runs out of fuel with fewer, from the same memories: it
takes the same path, and runs out sooner.
:::

:::readable Koan.Func.memRunsFrom Koan.Func.memRunsFrom_enter Koan.Func.memRunsFrom_run (pin := Koan.Func.run) (fingerprint := "4735426226280157718")
*Definition and theorems: the runs of a function from given memories.* The
runs of $`f` of $`M` from given memories are its runs with memory, on each
argument vector $`\vec{v}` and from each memories $`S`, at each budget, each
return carrying the values it returns and the memories it ends with:

$$`\mathrm{runs}^S_{M,f}(\vec{v}, S)(k) = \mathrm{run}_{M,f}(\vec{v}, k) \mathbin{@} S`

When $`f` starts on $`\vec{v}` at its entry block's ops $`b^*` in the
environment $`E`, its run from $`S` is
$`\mathrm{call}_M(k, f, E, b^*) \mathbin{@} S`, finished: a call's run in its
frame, without the steps it leaves. When $`f` does not start, every path
is stuck.
:::

:::readable Koan.Func.memRunsFrom_fuelMonotone Koan.Func.memRunsFrom_exhausted_down (pin := Koan.FuelMonotone) (fingerprint := "8502268750852023919")
*Theorems: runs from given memories at every budget.* The runs of every
function from given memories are fuel-monotone, as the runs with memory
are ({ref "The-koan-specification--Memory--Runs-with-memory-at-every-budget"}[runs with memory at every budget]),
and one that runs out of fuel runs out of fuel with fewer steps.
:::

:::readable Koan.Func.memRuns_eq_fromState Koan.Func.memRuns_ret_iff Koan.Func.memRuns_ub_iff Koan.Func.memRuns_exhausted_iff (pin := Koan.Func.memRuns) (fingerprint := "14837071985617556913")
*Theorems: runs with memory are the runs from the memories a run starts
with.* The
{ref "The-koan-specification--Memory--Runs-with-memory"}[runs with memory]
of a function at the items $`L` are its runs from $`\mathrm{start}(L)`,
the memories that hold $`L`'s starting allocations, with the memories they
end with dropped. So at each budget, a run with memory returns
$`\vec{w}` exactly when the run from $`\mathrm{start}(L)` returns
$`(\vec{w}, T)` for some memories $`T`, and hits UB, or runs out of fuel,
exactly when the run from $`\mathrm{start}(L)` does.
:::

:::readable Koan.Func.memRuns_isRefinedBy_of_from (pin := Koan.Func.memRuns) (fingerprint := "17007148615327846534")
*Theorem: runs with memory refine when runs from the memories a run starts
with do.*
The {ref "The-koan-specification--Memory--Runs-with-memory"}[runs with memory]
of a function are its runs from $`\mathrm{start}(L)`, with the memories
they end with dropped. So when the behaviour of $`f'` in $`M'` from
$`\mathrm{start}(L)` refines that of $`f` in $`M`, values and memories,
the behaviour with memory of $`f'` refines that of $`f`:

$$`\mathrm{obs}(\mathrm{runs}^S_{M,f}(\vec{v}, \mathrm{start}(L))) \sqsubseteq \mathrm{obs}(\mathrm{runs}^S_{M',f'}(\vec{v}', \mathrm{start}(L))) \implies \mathrm{obs}(\mathrm{runs}^{\mathrm{mem}}_{M,f}(\vec{v})) \sqsubseteq \mathrm{obs}(\mathrm{runs}^{\mathrm{mem}}_{M',f'}(\vec{v}'))`
:::
