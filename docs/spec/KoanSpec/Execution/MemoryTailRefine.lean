import VersoManual
import Koan.Execution.MemoryTailRefine
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on a tail call's callee, refined with memory, which renders
`Koan.Execution.MemoryTailRefine` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "A tail call's callee, refined with memory: readable blocks" =>

:::moduleDocs (fingerprint := "12595866175661965233")
:::

:::readable Koan.Func.memCall_eq_tail (pin := Koan.Func.memTail) (pin := Koan.Func.memCall) (fingerprint := "5908408543506101812")
*Theorem: a call from the memories a tail call leaves is its callee.* When
the dialect's places do the default, the call of a function on $`w^*` from
$`\mathrm{exit}(S)`, the caller's frame left, is the tail call's callee
from $`S`, entered on $`w^*`, each return $`((\vec{w}, T), k)` mapped to
$`((\vec{w}, \mathrm{exit}(T)), k)`: the callee keeps the frame it
enters in its caller's place, and the call leaves it (ADR-2026-11-09-1553;
#53's stage 3b).
:::

:::readable Koan.outMem Koan.Ev.outMem Koan.MemAllowedOut (pin := Koan.SomeUB) (fingerprint := "5892771794222728289")
*Definitions: allowed once the memories are mapped.* Mapping a return by
$`F` maps its memories and keeps its values; a way of ending is mapped so
on a return and kept otherwise. The source allows a target's path once the
memories are mapped by $`F` as it allows it (the section on black boxes
with memory), but with a return of memories $`S` allowing one of $`S'`
when $`F(S) \sqsubseteq F(S')`.
:::

:::readable Koan.MemAllowedOut.of_someUB Koan.MemAllowedOut.of_not Koan.MemAllowedOut.of_step Koan.MemAllowedOut.id_iff Koan.MemAllowedOut.of_runs (pin := Koan.MemAllowedOut) (fingerprint := "60208251617756705")
*Theorems: the ways to allow once the memories are mapped.* UB at some
budget allows every path; a path that hits UB, is stuck or runs out of
fuel is allowed by every source; a path allowed by the rest of a run is
allowed by the whole, when each way that the rest ends is a way the whole
ends; and with the identity, a source allows a path once the memories are
mapped exactly when it allows it.
A path allowed by one run is allowed by any run that has its paths.
:::

:::readable Koan.run_outMem Koan.run_outMem_inv Koan.MemAllowedOut.of_map Koan.MemAllowedOut.to_map Koan.Ev.outMem_good (pin := Koan.MemAllowedOut) (pin := Koan.Ev.outMem) (fingerprint := "11766998915630256755")
*Theorems: mapping the memories of a run.* Each path of a run, mapped, is
a path of the run with its returns mapped by $`F`, and each path of that
run is such a path, which is not stuck when the mapped one is not. A source
allows a path once the memories are mapped by $`F` exactly when the source
with its returns mapped by $`F` allows the mapped path. Mapping keeps a
path that is not stuck and does not run out of fuel so.
:::

:::readable Koan.MemCallsRefined.results Koan.MemCallsRefined.tailCallable (pin := Koan.MemCallsRefined) (fingerprint := "18146467862628386480")
*Theorems: the target runs each tail call as the source does.* When every
call of the target is the same function as the source's or a black box
with memory, the source's and the target's functions that a symbol names
give results of the same types, so a tail call of either is stuck on the
same callers; and, as they have the same result attributes too, the target
can tail-call each symbol that the source can.
:::

:::readable Koan.Func.MemTailsAt.source (pin := Koan.MemPickMonotone) (fingerprint := "769964783186763682")
*Theorem: a tail call of the target is a tail call of the source, with
memory.* Let the operands $`v^*` refine $`v'^*` and the memories $`S`
refine $`S'`, let the target tail-call each symbol that the source can,
and let the rule of $`o` be monotone with memory when its callee is
picked. If $`o` in the target, on $`v'^*`, from $`S'`, tail-calls $`s`
on $`a'^*` from $`S_1'`, then either $`o` in the source, on $`v^*`, from
$`S`, tail-calls the same $`s` on arguments $`a^*` that $`a'^*` refines
from memories $`S_1` that $`S_1'` refines, or the callee of $`o` is picked
and its rule may end with UB in the source, which allows anything.
:::
