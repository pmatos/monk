import VersoManual
import Koan.Execution.MemoryRefineUp
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on returns and UB with memory, followed
back, which renders `Koan.Execution.MemoryRefineUp` (ADR-2026-11-05-2012).
Each block explains declarations of that module and pins their fingerprint;
the build fails when the Lean changes under it.
-/

#doc (Manual) "Returns and UB with memory, followed back: readable blocks" =>

:::moduleDocs (fingerprint := "3928020781125977965")
:::

:::readable Koan.Func.memOps_allowed (pin := Koan.MemAllowedOut) (pin := Koan.MemTailCase) (pin := Koan.MemCallsRefined) (pin := Koan.MemMonotoneOps) (pin := Koan.Func.MemOpsMonotone) (fingerprint := "10531665747956540164")
*Theorem: every return and UB of the target with memory, allowed.* Let
the target module $`M'` run each call with memory as the source $`M`
does, and every op of $`M`'s functions, of $`f` and of $`o^*` that runs by
its own rule be monotone with memory. Let $`E \sqsubseteq E'` and
$`S \sqsubseteq S'`. Then each return and each UB of
$`\mathrm{ops}_{M'}(n, f, E', o^*) \mathbin{@} S'` is allowed by
$`N \mapsto \mathrm{ops}_M(N, f, E, o^*) \mathbin{@} S` once the memories
are mapped by $`F`: UB at some budget, or a return at some budget of values
that the target's refine and memories $`T` with $`F(T) \sqsubseteq F(T')`.
When the places of both modules' functions and of $`f` do the default,
$`F` leaves the innermost frame; when every call
names the same function in both modules, $`F` is the identity. A tail
call's callee keeps its frame, and a black box speaks of the memories after
a call's frame is left, so a tail call of a black box is allowed only once
that frame is left.

The proof is the one for runs in the set monad, by strong induction on
$`n`, for every function and from every memories. Each op runs alike in
both, on operands and from memories of which the target's refine the
source's, so what it does in the target is allowed by what it does in the
source, with memories that refine the source's after it. An op that picks
its callee picks in the source the symbol it picks in the target, from
memories that the target's refine, or its rule is UB in the source, since
the rule is monotone and the target can call each symbol that the source
can. No black box needs a budget here: a path that runs out of fuel asks
nothing.
:::
