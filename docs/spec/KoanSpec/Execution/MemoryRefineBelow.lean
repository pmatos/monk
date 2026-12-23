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

:::moduleDocs (fingerprint := "3597019974053842632")
:::

:::readable Koan.Func.memOps_allowedBelow (pin := Koan.MemAllowedBelowOut) (pin := Koan.MemTailCase) (pin := Koan.MemCallsRefined) (pin := Koan.MemCallsBounded) (pin := Koan.MemMonotoneOps) (pin := Koan.Func.MemOpsMonotone) (fingerprint := "15985164025473030879")
*Theorem: every path of the target with memory that runs out of fuel or
returns, allowed below a budget.* Let the target module $`M'` run each
call with memory as the source $`M` does, with its calls bounded by
$`\mathit{bound}`, and every op of $`M`'s functions,
of $`f` and of $`o^*` that runs by its own rule be monotone with memory.
Let $`E \sqsubseteq E'`, $`S \sqsubseteq S'`, and
$`(\mathit{bound} + 1)(N + 1) \le n`. Then each path of
$`\mathrm{ops}_{M'}(n, f, E', o^*) \mathbin{@} S'` that runs out of fuel or
returns is allowed below the ratio $`\mathit{bound} + 1` by
$`\mathrm{ops}_M(\cdot, f, E, o^*) \mathbin{@} S` at $`N`, once the
memories are mapped by $`F`: when the places of both modules' functions do the
default, $`F` leaves the
innermost frame; when every call names the same function in both modules,
$`F` is the identity. The proof is by strong induction on $`n`, from every
memories, as for runs in the set monad.
:::
