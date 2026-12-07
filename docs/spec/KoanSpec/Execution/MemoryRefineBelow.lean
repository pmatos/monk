import VersoManual
import Koan.Execution.MemoryRefineBelow
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on returns and running out of fuel with
memory, allowed below, which renders
`Koan.Execution.MemoryRefineBelow` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Returns and running out of fuel with memory, allowed below: readable blocks" =>

:::moduleDocs (fingerprint := "14018671292722172386")
:::

:::readable Koan.MemAllowedBelow.map_run (pin := Koan.MemAllowedBelow) (fingerprint := "16461158696861799638")
*Theorem: allowing a mapped run below.* Map the returns of a run by $`F`.
A path of the mapped run that runs out of fuel or returns comes from such
a path of the run. When $`F` keeps refinement, a source that allows the
path of the run below, mapped by $`F`, allows the mapped one.
:::

:::readable Koan.MemCallsRefined.tail_callee_allowedBelow (pin := Koan.MemCallsRefined) (pin := Koan.MemAllowedBelow) (fingerprint := "8784399870192582568")
*Theorem: a tail call's callee, followed down a budget.* A path of a tail
call's callee in the target that runs out of fuel or returns, at a large
enough budget, is allowed by the source's callee at $`N_0`, from memories
that the target's refine: as a call's callee is, from the memories with
the caller's frame left, which keeps refinement, each return mapped by
entering an empty frame, which keeps it too.
:::

:::readable Koan.Func.memOps_allowedBelow (pin := Koan.MemAllowedBelow) (pin := Koan.MemCallsRefined) (pin := Koan.MemCallsBounded) (pin := Koan.MemMonotoneOps) (pin := Koan.Func.MemOpsMonotone) (fingerprint := "12014248307321578665")
*Theorem: every path of the target with memory that runs out of fuel or
returns, allowed below a budget.* Let the target module $`M'` run each
call with memory as the source $`M` does, with its calls bounded by
$`\mathit{bound}`, and every op of $`M`'s functions,
of $`f` and of $`o^*` that runs by its own rule be monotone with memory.
Let $`E \sqsubseteq E'`, $`S \sqsubseteq S'`, and
$`(\mathit{bound} + 1)(N + 1) \le n`. Then each path of
$`\mathrm{ops}_{M'}(n, f, E', o^*) \mathbin{@} S'` that runs out of fuel or
returns is allowed below the ratio $`\mathit{bound} + 1` by
$`\mathrm{ops}_M(\cdot, f, E, o^*) \mathbin{@} S` at $`N`. The proof is by
strong induction on $`n`, from every memories, as for runs in the set
monad.
:::
