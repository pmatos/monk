import VersoManual
import Koan.Execution.MemoryFree
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on touching no memory, which renders
`Koan.Execution.MemoryFree` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Touching no memory: readable blocks" =>

:::moduleDocs (fingerprint := "12376535693619729006")
:::

:::readable Koan.Effects.TouchesNoMemory Koan.Effects.TouchesNoMemory.of_le (pin := Koan.Effects) (pin := Koan.Effects.Le) (fingerprint := "15810582495288734480")
*Definition and theorem: a set of effects that touches no memory.* A set of
{ref "The-koan-specification--Execution--Effect-sets"}[effects] $`E` touches
no memory when, for every memory $`x`, $`E` reads, writes and allocates in
no $`x`. A set of effects below one that touches no memory touches none.
:::

:::readable Koan.MemSet.has_map Koan.Effects.TouchesNoMemory.of_map (pin := Koan.MemSet.map) (pin := Koan.Effects.map) (fingerprint := "11886777557403659478")
*Theorems: renaming memories.* Rename the memories of a set of memories by
$`f`: it holds $`f(x)` for each memory $`x` it held. So a set of effects
that touches no memory once its memories are renamed touched none before.
:::

:::readable Koan.SymbolTable.ReachesNoMemory Koan.SymbolTable.ReachesNoMemory.of_summary Koan.SymbolTable.ReachesNoMemory.own Koan.SymbolTable.ReachesNoMemory.callee Koan.SymbolTable.ReachesNoMemory.picked Koan.SymbolTable.ReachesNoMemory.places (pin := Koan.SymbolTable.reach) (pin := Koan.SymbolTable.summary) (fingerprint := "15670136164088260564")
*Definition and theorems: a function that reaches no memory.* The function
of a symbol table named by $`s` reaches no memory when every function that
the walk from $`s` reaches, $`s`'s own included, declares no memory effect
for any of its ops nor at the places of its signature; and, when one of the functions it reaches has an op
that picks its callee, which may call any function of the table (#48), no
function of the table declares a memory effect for any of its ops. The
walk follows only calls that name functions of the table: a call to any
other symbol is stuck, so it reaches nothing.

* A function whose
  {ref "The-koan-specification--Execution--Function-summaries"}[summary]
  touches no memory reaches no memory: the summary holds what a caller sees
  of every op of every function it reaches and the effects of their places,
  and an op that picks its callee puts every effect in it. The converse
  fails for a call that names no function of the table, which adds every
  effect to the summary. The theorem `.places` carries the places of a
  function whose ops touch no memory, which the walk needs to say that a
  call leaves the memories alone (#53, stage 3d-1).
* Each op of a function that reaches no memory declares no memory effect,
  and each function that it calls reaches no memory, since that function
  reaches nothing that its caller does not. Each function that one of its
  ops may pick reaches no memory, since then no function of the table
  declares a memory effect.
:::

:::readable Koan.IgnoresMemory Koan.IgnoresMemory.lift Koan.IgnoresMemory.map (fingerprint := "16413767009500094832")
*Definition and theorems: a computation that ignores the memories.* A
computation $`c` in the state layer ignores the memories when, for all
memories $`S` and $`T`:

* if $`c` from $`S` may end in UB for the reason $`r`, then from $`T` it
  may too;
* if $`c` from $`S` may end with the results $`a` and the memories $`S'`,
  then $`S' = S`, and $`c` from $`T` may end with $`a` and $`T`.

A computation of the set monad run in the state layer ignores the memories,
since it keeps them, and mapping the results of a computation that ignores
them keeps it so.
:::

:::readable Koan.OpsIgnoreMemory (pin := Koan.OwnRuleHas) (fingerprint := "5602996743610009959")
*Definition: ops that ignore the memories where they touch none.* The ops
of a dialect ignore the memories where they touch none, in a semantics with
memory, when each op that has no callee, and that
declares no memory effect, ignores the memories on every operand vector: by
its meaning when it is not a terminator, and by its exit when it is; and
the rule of each op whose callee is picked, and that declares no memory
effect, ignores the memories, whatever the run says it can call. The
{ref "The-koan-specification--Memory--Memory-obligations"}[memory obligations]
do not give it: they compare runs from memories with the same allocations
only, and say nothing of the frames.
:::

:::readable Koan.Ev.notStuck_ok Koan.Ev.notStuck_ub Koan.Ev.mapRet Koan.atMemSteps Koan.atMem Koan.Ev.NotStuck.mapRet Koan.Ev.dropLeft_mapRet (pin := Koan.Ev.NotStuck) (pin := Koan.Ev.dropLeft) (fingerprint := "12839772655775132835")
*Definitions and theorems: a path with other memories.* A path that ends
with a result, or in UB, is not stuck. A path of a run can have the
memories it returns replaced: a return of $`((\vec{w}, S), k)` from a run
of ops becomes $`((\vec{w}, T), k)`, and a return of $`(\vec{w}, S)` from a
run of a function becomes $`(\vec{w}, T)`; every other path is kept. A path
that is not stuck stays so, and dropping the steps a run leaves commutes
with the replacement.
:::
