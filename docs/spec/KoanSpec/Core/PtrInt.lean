import VersoManual
import Koan.Core.PtrInt
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the rules of pointers as integers, which
renders `Koan.Core.PtrInt` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Rules of pointers as integers: readable blocks" =>

:::moduleDocs (fingerprint := "7093568371679897053")
:::

:::readable Koan.Core.poisonExposePointer Koan.Core.ptrExposeRule (pin := Koan.MonadMemory) (pin := Koan.MonadUB) (pin := Koan.RunItems) (fingerprint := "14373778108508925277")
*Definition: the rule of $`\mathsf{ptr\_expose}`.* Let a run's memories
have the layout entries $`\ell`, let the run name the core's memory $`x` as
$`\rho(x)` and give the items $`L`. For $`\mathsf{ptrExpose}~N~W` on the
pointer $`p`:

* if $`p` is poison, immediate UB, for the reason "a ptr\_expose of a
  poison pointer";
* otherwise the memory effect's exposure of $`p` in $`\rho(N)` under the
  run's address policy $`L.\mathrm{addrs}(N)`, at the pointer width
  $`P = \ell(\rho(N)).\mathrm{pointer}`: the allocation's address plus the
  offset of $`p`, modulo $`2^P`, cut or padded to $`W` bits. It is UB when
  no address may be given.

A valid module has $`W = P`, so the cut and the padding only make the rule
total for a module that `koan-ref run` runs without validating it.
:::

:::readable Koan.Core.ptrFromIntRule (pin := Koan.MonadMemory) (pin := Koan.RunItems) (fingerprint := "18340243227987183011")
*Definition: the rule of $`\mathsf{ptr\_from\_int}`.* For
$`\mathsf{ptrFromInt}~N~W` on the integer $`i`, with $`P` as above: when
$`i` is defined, the pointer that the memory effect turns $`i`, cut or
padded to $`P` bits, back into in $`\rho(N)` under the run's resolver
$`L.\mathrm{resolvers}(N)`: a pointer into a live, exposed allocation that
holds the address, the end included, or a pointer with no provenance. When
$`i` is poison, the result is poison, and the call still counts, with the
address $`0`, which no allocation holds: memories that refine each other
then keep equal counts.
:::

:::readable Koan.Core.ptrExposeRule_map Koan.Core.ptrFromIntRule_map (pin := Koan.MonadMorphism) (fingerprint := "2338585038033633642")
*Theorems: a morphism maps the rules.* A monad morphism that keeps UB and
exposing maps the rule of $`\mathsf{ptr\_expose}` in the one monad to the
same rule in the other, and one that keeps turning integers back into
pointers maps the rule of $`\mathsf{ptr\_from\_int}`, on every operand.
:::
