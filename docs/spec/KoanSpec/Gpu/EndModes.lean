import VersoManual
import Koan.Gpu.EndModes
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the modes of the core and `gpu` that
see the end of a return, which renders `Koan.Gpu.EndModes`
(ADR-2026-11-05-2012). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Modes of the core and gpu that see the end of a return: readable blocks" =>

:::moduleDocs (fingerprint := "3550749582759905915")
:::

:::readable Koan.Gpu.RunEnd Koan.Gpu.EndLeaf Koan.Gpu.endTree Koan.Gpu.exhaustiveEnd Koan.Gpu.exhaustiveNaNEnd Koan.Gpu.scriptedEnd Koan.Gpu.sampledEnd (pin := Koan.ObservedEnd) (pin := Koan.Func.memEndTree) (pin := Koan.ChoiceTree.explore) (pin := Koan.ChoiceTree.exploreNaN) (pin := Koan.ChoiceTree.script) (pin := Koan.ChoiceTree.sample) (fingerprint := "15094034990996775015")
*Definition: the modes on a function of the sum that see the end of each
return.* At a work-item, for a function $`f` of a module $`M` of the sum,
arguments $`\vec{v}` and fuel $`k`, the tree is the tree of $`f`'s run with
memory that sees each return at its end, from the memories that hold the
globals of $`M`'s own table, where each memory has its entry in $`M`'s
data layout and the run names the sum's
memories by their numbers. The end of a return compares no addresses, and
the memory numbered $`n` is the memory $`n` of the run. Exhaustive mode,
the walk that tries a few NaNs, scripted mode and sampled mode walk this
tree as they walk the tree that sees a return as its values.
`koan-ref run --world` computes these four.
:::

:::readable Koan.Gpu.exhaustiveEnd_memOutcomes Koan.Gpu.exhaustiveNaNEnd_memOutcomes Koan.Gpu.scriptedEnd_memOutcomes Koan.Gpu.sampledEnd_memOutcomes (pin := Koan.Run.outcomes) (pin := Koan.ChoiceTree.Leaf.pathEnd) (pin := Koan.Func.memEndRuns) (fingerprint := "12270117915201378638")
*Theorems: the modes give the outcomes of the run with memory, seen at
their ends.* At every work-item, within its choice budget, exhaustive mode
on a function of the sum lists exactly the outcomes of its run with memory
at the fuel it runs with, each return seen at its end. Each outcome that
the walk that tries a few NaNs lists is one of them, and all of them when
no path it lists made a NaN choice. Scripted mode on a sequence that fits
gives one of them, and so does sampled mode, whatever the generator: the
values it draws are a sequence that fits the run.
:::

:::readable Koan.Gpu.observedRuns_of_memEnd (pin := Koan.Func.observedRuns) (fingerprint := "8322927630799775793")
*Theorem: a return or UB that a mode reports is an outcome of the spec's
traced runs.* Neither the core nor `gpu` shows an event, so a return or UB
of a function's run with memory at some fuel, each return seen at its end,
is an outcome of its traced runs at the module's layout, with an empty
trace, where the end of a return compares no addresses.
:::
