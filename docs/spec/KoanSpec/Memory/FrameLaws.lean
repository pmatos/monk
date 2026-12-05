import VersoManual
import Koan.Memory.FrameLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on frame laws, which renders
`Koan.Memory.FrameLaws` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Frame laws: readable blocks" =>

:::moduleDocs (fingerprint := "17204995570015383860")
:::

:::readable Koan.Memory.Memories.enter_mem Koan.Memory.Memories.exit_enter (fingerprint := "8548626032433615812")
*Theorem: entering a call touches no memory.* Entering a call changes no
memory, and entering a call then leaving it at once gives back the
memories as they were: $`\mathrm{exit}(\mathrm{enter}(S)) = S`.
:::

:::readable Koan.Memory.Memories.empty_mem (fingerprint := "8753155263587546146")
*Theorem: no memory yet.* Every memory of the empty memories is the empty
memory.
:::

:::readable Koan.Memory.Memories.lookup_filter (fingerprint := "378918675160639182")
*Theorem: dropping one name from a table.* For $`x \neq y`, the memory
$`y` of a table without its pairs named $`x` is the memory $`y` of the
table.
:::

:::readable Koan.Memory.Memories.set_mem_self Koan.Memory.Memories.set_mem_ne Koan.Memory.Memories.set_frames (fingerprint := "10806047453377900045")
*Theorem: replacing one memory.* In $`S[x := m]`, the memory $`x` is
$`m`, every memory $`y \neq x` is $`S`'s, and the frames are $`S`'s. The
first two use no axiom.
:::

:::readable Koan.Memory.Memories.kill_kill (fingerprint := "13408903095328577376")
*Theorem: freeing a freed block changes nothing.* Killing a killed block
gives the killed block: $`\mathrm{kill}(\mathrm{kill}(b)) = \mathrm{kill}(b)`.
:::

:::readable Koan.Memory.Memories.free_get Koan.Memory.Memories.free_length (fingerprint := "1186102360098676081")
*Theorem: a free kills only its own allocation.* After freeing $`b` of
$`y`, the allocation $`a` of $`x` is $`\mathrm{kill}` of what it was when
$`(y, b) = (x, a)`, and as it was otherwise. No memory gains or loses an
allocation.
:::

:::readable Koan.Memory.Memories.freeAll_get Koan.Memory.Memories.freeAll_length Koan.Memory.Memories.freeAll_frames (fingerprint := "14511259530435738273")
*Theorem: freeing a list kills exactly what it lists.* After freeing the
list $`l`, the allocation $`a` of $`x` is killed when $`(x, a) \in l`, and
as it was otherwise. No memory gains or loses an allocation, and the
frames stay as they were.
:::

:::readable Koan.Memory.Memories.exit_frames Koan.Memory.Memories.exit_get Koan.Memory.Memories.exit_length (fingerprint := "11601480306735220439")
*Theorem: leaving a call frees exactly its frame.* When the frames of
$`S` are $`\mathit{fr}~\mathit{fr}^*`, leaving the call pops
$`\mathit{fr}`, so the frames are $`\mathit{fr}^*`; it kills the
allocation $`a` of $`x` when $`(x, a) \in \mathit{fr}`, and leaves every
other allocation, of every memory, as it was. Leaving a call never adds
or removes an allocation.
:::

:::readable Koan.Memory.Memories.exit_enter_frames_length (fingerprint := "950661225241381927")
*Theorem: a tail call keeps the frame depth.* Inside a call, when the
memories $`S` have a frame, leaving the call and entering another,
$`\mathrm{enter}(\mathrm{exit}(S))`, gives memories with as many frames
as $`S`. So the callee of a proper tail call runs at its caller's frame
depth, the number of calls that have not returned
(ADR-2026-11-09-1553).
:::

:::readable Koan.Memory.Memories.record_mem Koan.Memory.Memories.alloc_fst Koan.Memory.Memories.alloc_mem_self Koan.Memory.Memories.alloc_mem_ne (fingerprint := "9741408935499877893")
*Theorem: an allocation touches only its own memory.* Recording an
allocation changes no memory. Allocating in the memory $`x` gives the
pointer $`(|\mathit{mem}(x)|, 0)`, makes $`x` the memory model's
allocation in $`\mathit{mem}(x)`, and leaves every other memory as it
was.
:::

:::readable Koan.Memory.Memories.alloc_stack_frames Koan.Memory.Memories.alloc_frames (fingerprint := "2942888183473911099")
*Theorem: only a stack allocation joins a frame.* When the frames of
$`S` are $`\mathit{fr}~\mathit{fr}^*`, a stack allocation in $`x` makes
them $`((x, |\mathit{mem}(x)|)~\mathit{fr})~\mathit{fr}^*`. An allocation
of any other kind leaves the frames as they were.
:::

:::readable Koan.Memory.Memories.enter_alloc_exit Koan.Memory.Memories.enter_alloc_exit_load (fingerprint := "8486334993705473408")
*Theorem: a call's stack allocation is freed when the call returns.* Enter
a call, allocate $`n` units on the stack of the memory $`x`, aligned to
$`\alpha` units, and leave the call. Then the new allocation,
$`|\mathit{mem}(x)|`, is a block of the stack kind and the alignment
$`\alpha`, of $`n` poisons, no longer live, with no address and not
constant, and
every load from it, at
any offset, of any size and of any alignment, faults with
$`\mathsf{freed}`
(ADR-2026-11-09-1548).
:::
