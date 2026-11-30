import VersoManual
import Koan.Execution.TraceEscape
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on what an external call lets escape,
which renders `Koan.Execution.TraceEscape` (ADR-2026-11-05-2012). Each block
explains declarations of that module and pins their fingerprint; the build
fails when the Lean changes under it.
-/

#doc (Manual) "What an external call lets escape: readable blocks" =>

:::moduleDocs (fingerprint := "4999730059953797061")
:::

:::readable Koan.TraceState.Live Koan.TraceState.instDecidableLive Koan.TraceState.escapePtr Koan.TraceState.escapePtrs Koan.TraceState.ptrsIn (fingerprint := "4734328372564221220")
*Definition: letting a pointer's allocation escape.* The allocation $`a`
of the memory $`x` is live in the traced state $`s` when the memory has
an allocation $`a` that is not freed. A pointer $`p` of the memory
numbered $`n`, where that memory is $`\mu(n)`, lets escape the
allocation it has provenance for, $`(\mu(n), p.\mathrm{prov})`, when that
allocation is live: it joins the end of the escaped list unless it is
there already. A pointer with no provenance lets nothing escape.
$`\mathrm{escape}_s(q_1, \dots, q_k)` lets the pointers $`q_1, \dots, q_k`
do so, in order. $`\mathrm{ptrs}_s(x, a)` lists the pointers that the
units of a live allocation hold, in the order of its units, and none of an
allocation that is not live.
:::

:::readable Koan.Memory.Memories.allocs Koan.Memory.Memories.mem_lookup_allocs Koan.Memory.Memories.mem_allocs Koan.TraceState.unescaped Koan.filter_length_le_of_imp Koan.filter_length_lt_of_imp (fingerprint := "1889454835429890166")
*Definition: the allocations that may still escape.* The allocations of
the memories' table are those of each memory it holds, and every
allocation of a memory is one of them. $`\mathrm{unescaped}(s)` counts
the allocations of the table that are not in the escaped list. A filter
by a test keeps no more elements than a filter by a weaker test, and fewer
when the weaker one keeps an element that the first drops.
:::

:::readable Koan.TraceState.escape_cases Koan.TraceState.escapePtr_cases Koan.TraceState.escapePtr_mem Koan.TraceState.escapePtrs_mem Koan.TraceState.escapePtr_prefix Koan.TraceState.escapePtrs_prefix Koan.TraceState.escapePtrs_cases (fingerprint := "14926155401827475185")
*Theorems: escaping only adds.* Letting an allocation escape keeps the
memories, and either changes nothing or adds at the end of the escaped
list a live allocation that was not in it. So letting pointers'
allocations escape keeps the memories, keeps the escaped list as a
prefix, and either changes nothing or lowers $`\mathrm{unescaped}(s)`.
:::

:::readable Koan.TraceState.reach Koan.TraceState.escapeCall (fingerprint := "205995515574377254")
*Definition: what an external call lets escape.* The walk from the handle
$`k` takes the escaped allocation of handle $`k`, if any, lets escape the
pointers its units hold, in order, and goes on from the handle $`k + 1`:

$$`\mathrm{reach}_s(k) = \begin{cases} \mathrm{reach}_{s'}(k + 1) & k < |s.\mathrm{escaped}|,\ s' = \mathrm{escape}_s(\mathrm{ptrs}_s(s.\mathrm{escaped}_k)) \\ s & \text{otherwise} \end{cases}`

It ends: each step either lowers $`\mathrm{unescaped}(s)` or leaves the
list and moves $`k` towards its end. An external call on arguments that
hold the pointers $`\vec{q}` lets escape

$$`\mathrm{escapeCall}_s(\vec{q}) = \mathrm{reach}_{\mathrm{escape}_s(\vec{q})}(0)`

the pointer arguments first, then, handle by handle, what escaped memory
points into. The order comes from positions, never from allocation ids.
:::

:::readable Koan.TraceState.reach_mem_prefix Koan.TraceState.escapeCall_mem Koan.TraceState.escapeCall_prefix (fingerprint := "16058712935879670212")
*Theorems: an external call keeps the memories and the handles.* What an
external call lets escape keeps the memories, and the escaped list it
starts from is a prefix of the one it gives: each allocation that had
escaped keeps its handle.
:::
