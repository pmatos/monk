import VersoManual
import Koan.Core.StoreWrites
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on a store declared without a write,
which renders `Koan.Core.StoreWrites` (ADR-2026-11-05-2012). Each block
explains declarations of that module and pins their fingerprint; the build
fails when the Lean changes under it.
-/

#doc (Manual) "A store declared without a write: readable blocks" =>

:::moduleDocs (fingerprint := "12996445706177714314")
:::

:::readable Koan.Core.Unlawful.storeNoWrite Koan.Core.Unlawful.store_typesValid (pin := Koan.Core.Op.effects) (fingerprint := "16362516833175612185")
*Definition: a declaration without a write.* The declaration gives every
core op its
{ref "The-koan-specification--Execution--Core-effects"}[effects],
but the store of an integer, $`\mathsf{store}_N~o~W~a`, only
$`\mathsf{may\text{-}ub}`: it leaves out $`\mathsf{writes}(N)`. The store
of a pointer keeps its write. A store of an $`\mathsf{i8}` through a
pointer of memory 0 is a valid op instance.
:::

:::readable Koan.Core.Unlawful.storeAlign_i8 Koan.Core.Unlawful.oneUnit_store (pin := Koan.Memory.Memories.store) (pin := Koan.Core.Unlawful.oneUnit) (fingerprint := "12444863645558891234")
*Theorems: a store of one unit.* An $`\mathsf{i8}` is stored to the
default memory aligned to 1, so the store of the $`\mathsf{i8}` 1 through
the pointer to the one unit of $`S_0`, the memories of the section on a
load declared without a read whose one allocation holds 0, gives $`S_1`,
the same memories with that unit holding 1.
:::

:::readable Koan.Core.Unlawful.storeNoWrite_unlawful (pin := Koan.LawfulDialectEffects) (fingerprint := "11602132241264633277")
*Theorem: the obligations reject the declaration.* Over the core's own
{ref "The-koan-specification--Memory--The-core___s-rules-with-memory"}[semantics with memory],
the declaration above is not lawful in its effects. The obligation on an
op that declares no write of memory 0 asks that every path that ends keep
the units that memory 0 held. But the store from $`S_0` ends in $`S_1`,
whose one unit holds 1 where $`S_0`'s held 0, so it writes memory 0, which
the declaration left out. This is the counterpart for stores of the
rejection of a load declared without a read, which the human asked for on
2026-11-10, on pmatos/funk#231.
:::
