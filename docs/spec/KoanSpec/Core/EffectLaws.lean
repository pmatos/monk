import VersoManual
import Koan.Core.EffectLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the core dialect's effect
obligations, which renders `Koan.Core.EffectLaws` (ADR-2026-11-05-2012).
Each block explains declarations of that module and pins their
fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "The core dialect's effect obligations: readable blocks" =>

:::moduleDocs (fingerprint := "7799991524675494883")
:::

:::readable Koan.Core.lawfulDialectEffects (pin := Koan.LawfulDialectEffects) (fingerprint := "8339680875522649022")
*Theorem: the core dialect is lawful in its effects.* Every effect that a
core op leaves out, it does not have. Every core op but
$`\mathsf{alloca}`, the loads and stores, $`\mathsf{fieldaddr}`,
$`\mathsf{globaladdr}`, $`\mathsf{funcaddr}`, the copies and moves, the fills,
$`\mathsf{ptr\_expose}` and $`\mathsf{ptr\_from\_int}` touches no memory
and reads no item: each is
{ref "The-koan-specification--Memory--The-core___s-rules-with-memory"}[tied],
running with memory by its rule in the set monad and keeping the memories.
So for each such op, the three theorems above carry from the set monad to
the semantics with memory by that op's own tie, and so do the memory
obligations, which every computation with no memory meets.
$`\mathsf{alloca}` meets each obligation by
{ref "The-koan-specification--Memory--Stack-allocation-obligations"}[its own rule with memory]:
it is never UB, its result is never poison, it writes and reads no memory,
and it allocates only in the memory of its result. $`\mathsf{load}` meets
each by
{ref "The-koan-specification--Memory--Load-obligations"}[its own rule with memory]:
it writes no memory, allocates in none and reads only the memory of its
pointer, and it declares may-UB and may produce poison. $`\mathsf{store}`
meets each by
{ref "The-koan-specification--Memory--Store-obligations"}[its own rule with memory]:
it writes only the memory of its pointer, reads none, its own included,
allocates in none, makes no poison, since it gives no result, and declares
may-UB. The loads and stores of a pointer and of a float meet each as
$`\mathsf{load}` and $`\mathsf{store}` do. $`\mathsf{fieldaddr}` meets each by
{ref "The-koan-specification--Memory--Field-address-obligations"}[its own rule with memory]:
it is never UB, its result is poison only on a poison operand, and it
writes, reads and allocates in no memory, as its empty effect set
declares. $`\mathsf{globaladdr}` meets each by
{ref "The-koan-specification--Memory--Global-address-obligations"}[its own rule with memory]:
it is never UB, its result is never poison, and it writes, reads and
allocates in no memory, as its empty effect set declares, and so does
$`\mathsf{funcaddr}` by
{ref "The-koan-specification--Memory--Function-address-obligations"}[its own rule with memory].
$`\mathsf{memcpy}` and $`\mathsf{memmove}` meet each by
{ref "The-koan-specification--Memory--Copy-and-move-obligations"}[their own rule with memory]:
they write and read only the memory of their pointers, allocate in none,
make no poison, since they give no result, and declare may-UB.
$`\mathsf{memset}` meets each by
{ref "The-koan-specification--Memory--Fill-obligations"}[its own rule with memory],
as $`\mathsf{store}` does. $`\mathsf{ptr\_expose}` and
$`\mathsf{ptr\_from\_int}` meet each by
{ref "The-koan-specification--Memory--Pointers-as-integers-obligations"}[their own rules with memory]:
they write no memory, allocate or free nothing, read only the memory of
their pointer, and give defined results on defined operands;
$`\mathsf{ptr\_expose}` declares may-UB, and $`\mathsf{ptr\_from\_int}`
is never UB. So a pass
may rely on the core ops' effect sets (ADR-2026-11-09-1541).
An assembly instruction satisfies the same declared read, write, allocation, poison and fault bounds through its checked world response. Replaying a response fixes its oracle and its accessible handles.
:::
