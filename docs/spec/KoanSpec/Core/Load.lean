import VersoManual
import Koan.Core.Load
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the load rules, which renders
`Koan.Core.Load` (ADR-2026-11-05-2012). Each block explains declarations of
that module and pins their fingerprint; the build fails when the Lean
changes under it.
-/

#doc (Manual) "Load rules: readable blocks" =>

:::moduleDocs (fingerprint := "5363235483871821261")
:::

:::readable Koan.Core.loadShape (pin := Koan.MemLayout.bitsUnits) (pin := Koan.MemLayout.intAlign) (fingerprint := "13839339712271029468")
*Definition: the shape of a load.* A load of $`\mathsf{i}W` from a memory
whose
{ref "The-koan-specification--Abstract-syntax--Data-layouts"}[entry] is
$`e`, with the alignment $`a` when the op gives one, reads

$$`\lceil W / u_e \rceil \qquad \text{units, as an access aligned to} \qquad \begin{cases} a & \text{if } a \text{ is given} \\ \mathrm{align}_e(\mathsf{i}W) & \text{otherwise} \end{cases}`

where $`u_e` is the entry's unit width and $`\mathrm{align}_e(\mathsf{i}W)`
the natural alignment of $`\mathsf{i}W` in that memory, the least power of
two that is at least its units. In memory 0, an $`\mathsf{i32}` takes 4
units aligned to 4, and an $`\mathsf{i1}` one unit aligned to 1.
:::

:::readable Koan.Core.poisonPointer Koan.Core.loadResult Koan.Core.loadRule (pin := Koan.MonadMemory) (pin := Koan.MonadUB) (pin := Koan.Memory.decodeInt) (pin := Koan.Core.Op) (fingerprint := "17408020793851272306")
*Definition: the rule of $`\mathsf{load}`.* Let a run's memories have the
layout entries $`\ell`, and let the run name the core's memory $`x` as
$`\rho(x)`. For $`\mathsf{load}_N~o~W~a` on the pointer operand $`p`, let
$`e = \ell(\rho(N))`. In a monad with UB and the
{ref "The-koan-specification--Memory--The-memory-effect"}[memory effect]:

* if $`p` is poison, the rule is immediate UB, for the reason "a load
  through a poison pointer": some defined pointer in its place faults, as
  one with no provenance does;
* otherwise it is the
  {ref "The-koan-specification--Memory--The-memory-model"}[aligned load]
  through $`p`, from the memory $`\rho(N)`, of the units of $`\mathsf{i}W`
  at its alignment, as the shape of a load gives them. An access that
  faults is UB for the reason of its fault: no provenance, freed, out of
  bounds or misaligned, in that order. The units it loads are
  {ref "The-koan-specification--Memory--Values-in-units"}[decoded] as a
  value of $`\mathsf{i}W` in the byte order of $`e`, which is the one
  result $`[v]`.

Decoding ignores the bits past $`W` in the last unit, so an
$`\mathsf{i1}` loaded from `0xFF` is 1, and gives poison when a unit is
poison or a pointer's fragment: fresh memory reads poison, and so does a
punned load of a pointer (the human's rulings of 2026-11-11 on pmatos/funk#231). The
ordering $`o` does not change the rule: validation accepts only
$`\mathsf{nonatomic}`.
:::
