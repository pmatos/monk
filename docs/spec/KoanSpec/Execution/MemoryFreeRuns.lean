import VersoManual
import Koan.Execution.MemoryFreeRuns
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on runs that touch no memory, which
renders `Koan.Execution.MemoryFreeRuns` (ADR-2026-11-05-2012). Each block
explains declarations of that module and pins their fingerprint; the build
fails when the Lean changes under it.
-/

#doc (Manual) "Runs that touch no memory: readable blocks" =>

:::moduleDocs (fingerprint := "11346799311783640343")
:::

:::readable Koan.Func.memTail_ignoresMemory (pin := Koan.Func.memTail) (fingerprint := "5793970425666815703")
*Theorem: a tail call's callee keeps memories that its ops ignore.* Let
the dialect's places keep the memories where they touch none, and let the
callee's signature touch no memory. When the run of the callee's ops from
settled memories ignores the memories, on whatever arguments the places
give, so does the tail call's: leaving the caller's frame and entering a
fresh one gives back settled memories, and the places of its arguments
there ignore them.
:::

:::readable Koan.Module.memOps_ignoresMemory (pin := Koan.Func.memOps) (pin := Koan.OpsIgnoreMemory) (pin := Koan.PlacesIgnoreMemory) (fingerprint := "14551191230976095167")
*Theorem: runs of a function that touches no memory ignore the memories.*
Let the ops of the dialect ignore the memories where they touch none, and
let its hooks at the places of its signatures keep them where the places
touch none. Let
$`f` be the function of $`M` with the symbol $`s`, which reaches no
memory. Then every run with memory of ops of $`f`, from any of
its ops on, at every budget, that ends from the memories $`S` in a way that
is not stuck, returns $`S` if it returns, and ends the same way from any
memories $`T`, with $`T` in place of $`S`. Calls and recursion are
included.

The proof is by induction on the fuel, op by op. An op that runs by its own
rule declares no memory effect, since $`f` reaches no memory, so it ignores
the memories. A call runs its callee, which reaches nothing that $`f` does
not, in a frame, from the memories $`f` reached; the callee's run has
less fuel, so the induction covers it. An op that picks its callee may
call any function of the table, but then no function of the table touches
memory, so its rule ignores the memories and its callee reaches no
memory.
:::

:::readable Koan.Func.memRunsFrom_ignoresMemory Koan.Func.memRunsFrom_exhausted_iff (pin := Koan.Func.memRunsFrom) (pin := Koan.PlacesIgnoreMemory) (fingerprint := "1701742098054373344")
*Theorems: a function that touches no memory runs the same from any
memories.* For such a function, every way its run from given memories
$`S` ends that is not stuck returns $`S` if it returns, and the run from
any other memories $`T` ends the same way, with $`T`. So it runs out of fuel
from $`S` at a budget exactly when it does from $`T` at that budget.
:::

:::readable Koan.Func.memRunsFrom_boundedBy_of_finite (pin := Koan.FuncRuns.BoundedBy) (pin := Koan.exists_common_bound) (fingerprint := "9899130274770042430")
*Theorem: finitely many argument vectors bound a function that touches no
memory.* When $`f` reaches no memory and its parameter types
have finitely many argument vectors, one budget $`B` bounds its runs from
given memories: past $`B`, no run of $`f` from any memories runs out of
fuel unless it does at every budget. Each argument vector has its own
budget from the empty memories, finitely many have a largest, and the
memories do not change whether $`f` runs out of fuel.
:::
