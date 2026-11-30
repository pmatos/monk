import VersoManual
import Koan.Execution.Observe
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on pointers under a renaming, which
renders `Koan.Execution.Observe` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Pointers under a renaming: readable blocks" =>

:::moduleDocs (fingerprint := "7220944943084391807")
:::

:::readable Koan.Renaming Koan.Renaming.Injective Koan.Renaming.id Koan.Renaming.comp Koan.Renaming.id_injective Koan.Renaming.Injective.comp (fingerprint := "15677230007740267676")
*Definition: a renaming.* A renaming $`R` gives, for each memory $`x` and
allocation $`a` of the source, the allocation $`R_x(a)` of the target that
$`a` is renamed to, if it is renamed. It is _one-to-one_ when
$`R_x(a) = R_x(b)` only for $`a = b`. The identity renames each allocation
to itself, and $`R_1 ; R_2` renames $`a` to $`R_2(R_1(a))`.

*Theorem: one-to-one renamings compose.* The identity is one-to-one, and so
is $`R_1 ; R_2` when $`R_1` and $`R_2` are.
:::

:::readable Koan.Memory.Memories.freed Koan.Renaming.ptr Koan.Renaming.Covers (fingerprint := "14841659356482356555")
*Definition: a pointer under a renaming.* The allocation $`a` of the memory
$`x` is _freed_ in $`S` when $`S` has it and it is not live; a pointer into
it is _dangling_. Where the memory numbered $`n` is $`\mu(n)`, the pointer
$`p` of the memory numbered $`n` of a source whose memories are $`S` is seen
under $`R` as:

$$`R^{S}_n(p) = \begin{cases} p & \text{if } p \text{ has no provenance} \\ \mathsf{poison} & \text{if } p \text{ points into an allocation freed in } S \\ p[\mathrm{prov} := R_{\mu(n)}(a)] & \text{if } p \text{ points into } a \text{ otherwise} \end{cases}`

The renaming _covers_ $`p` when it renames $`a` in the last case.
:::

:::readable Koan.HasPtrs (fingerprint := "3550406926745271692")
*Definition: values that hold pointers.* A type of values holds pointers
when each value $`v` has a list of pointers, each with the number of its
memory, and $`f(v)` replaces each pointer $`p` of the memory numbered $`n`
by $`f_n(p)`, or by poison when that is $`\mathsf{poison}`. The laws:
replacing each pointer by itself changes nothing; two replacements in turn
are one; replacing keeps refinement; replacing more pointers by poison
refines less; and a pointer that a replacement keeps, as $`q`, is in each
value that refines the result.
:::

:::readable Koan.Memory.MemUnit.ptrs Koan.Memory.MemUnit.mapPtr (pin := Koan.instHasPtrsMemUnit) (fingerprint := "4886713783428312220")
*Definition: the pointers of a unit.* A unit of memory holds the pointer of
its fragment, if it is one, with the number of the pointer's memory.
Replacing it gives the fragment of the replacement, or a poison unit.
:::

:::readable Koan.TyPointers Koan.instHasPtrsDVal (pin := Koan.instHasPtrsList) (fingerprint := "7035878986673380056")
*Definition: a dialect's values that hold pointers.* A dialect says, for
each of its types, which pointers a value holds and how they are replaced,
with the laws of values that hold pointers. A typed value holds the
pointers of its value, and a list the pointers of its elements, in order.
:::
