import VersoManual
import Koan.Core.Pointer
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the pointer offset rules, which
renders `Koan.Core.Pointer` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Pointer offset rules: readable blocks" =>

:::moduleDocs (fingerprint := "17002449436527734232")
:::

:::readable Koan.Core.movePointer (pin := Koan.Memory.Pointer) (fingerprint := "4806597859714362113")
*Definition: a pointer moved.* For every
{ref "The-koan-specification--Memory--The-memory-model"}[pointer] $`p`,
with provenance $`\mathrm{prov}(p)` and offset $`\mathrm{off}(p)`, and
every integer $`k`, $`\mathrm{move}(p, k)` is the pointer with the
provenance $`\mathrm{prov}(p)` and the offset $`\mathrm{off}(p) + k`. The
offset is an integer of any size: it never wraps, and it may be negative
or past the end of the allocation.
:::

:::readable Koan.Core.ptraddValue (pin := Koan.Core.movePointer) (fingerprint := "13231974550898459188")
*Definition: the rule of $`\mathsf{ptradd}`.* For every width $`W`, every
pointer $`p` and $`k \in \mathbb{B}^W`:

$$`\mathsf{ptradd}_W(p, k) = \mathrm{move}(p, \mathrm{signed}(k))`

where $`\mathrm{signed}(k)` is $`k` read in two's complement, and
$`\mathsf{ptradd}_W` gives $`\mathsf{poison}` when either operand is
$`\mathsf{poison}`. So moving the pointer at offset 3 by the
$`\mathsf{i8}` value with every bit set gives the pointer at offset 2. The
rule is never UB: only an access through the result must be in bounds.
:::
