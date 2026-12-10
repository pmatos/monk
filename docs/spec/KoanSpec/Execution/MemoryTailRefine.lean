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

:::moduleDocs (fingerprint := "8519021072300274411")
:::

:::readable Koan.Func.memTail_eq_call (pin := Koan.Func.memTail) (pin := Koan.Func.memCall) (fingerprint := "17639522956307477260")
*Theorem: a tail call's callee is a call's callee, moved.* When the
dialect's places do the default, a proper tail call's callee from the
memories $`S`, entered on $`w^*`, is the call of it on $`w^*` from
$`\mathrm{exit}(S)`, the caller's frame left, each return
$`((\vec{w}, T), k)` mapped to $`((\vec{w}, \mathrm{enter}(T)), k)`, an
empty frame entered for the caller's frame to leave
(ADR-2026-11-09-1553).
:::

:::readable Koan.MemAllowed.map_run (pin := Koan.MemAllowed) (fingerprint := "16845487431114703255")
*Theorem: allowing a mapped run.* Map the returns of a run by $`F`. A
path of the mapped run comes from a path of the run, which is not stuck,
and does not run out of fuel when the path does not. When $`F` keeps
refinement, a source that allows the path of the run, mapped by $`F`,
allows the mapped one.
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
