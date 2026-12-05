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

:::moduleDocs (fingerprint := "4532178646120850931")
:::

:::readable Koan.Gpu.RunEnd Koan.Gpu.EndLeaf Koan.Gpu.endTree Koan.Gpu.exhaustiveEnd Koan.Gpu.exhaustiveNaNEnd Koan.Gpu.scriptedEnd Koan.Gpu.sampledEnd (pin := Koan.ObservedEnd) (pin := Koan.Func.memEndTree) (pin := Koan.ChoiceTree.explore) (pin := Koan.ChoiceTree.exploreNaN) (pin := Koan.ChoiceTree.script) (pin := Koan.ChoiceTree.sample) (fingerprint := "5043361722547104991")
*Definition: the modes on a function of the sum that see the end of each
return.* At a work-item, for a function $`f` of a module $`M` of the sum,
arguments $`\vec{v}` and fuel $`k`, the tree is the tree of $`f`'s run with
memory that sees each return at its end, from the memories that hold the
globals of $`M`'s own table, where each memory has its entry in $`M`'s
data layout and the run names the sum's
memories by their numbers. The table’s exported symbols name roots of each
return. The end of a return compares no addresses, and
the memory numbered $`n` is the memory $`n` of the run. Exhaustive mode,
the walk that tries a few NaNs, scripted mode and sampled mode walk this
tree as they walk the tree that sees a return as its values.
The scripted world uses the bounded tree in the section on running a script on the core and GPU.
:::

:::readable Koan.Gpu.quiet_memEndRuns Koan.Gpu.exhaustiveEnd_memOutcomes Koan.Gpu.exhaustiveNaNEnd_memOutcomes Koan.Gpu.scriptedEnd_memOutcomes Koan.Gpu.sampledEnd_memOutcomes (pin := Koan.Run.outcomes) (pin := Koan.ChoiceTree.Leaf.pathEnd) (pin := Koan.Func.memEndRuns) (fingerprint := "13652557140024199671")
*Theorems: the modes give the outcomes of the run with memory, seen at
their ends.* At every work-item, within its choice budget, exhaustive mode
on a function of the sum from which no assembly is reachable lists exactly the outcomes of its run with memory
at the fuel it runs with, each return seen at its end. Each outcome that
the walk that tries a few NaNs lists is one of them, and all of them when
no path it lists made a NaN choice. Scripted mode on a sequence that fits
gives one of them, and so does sampled mode, whatever the generator: the
values it draws are a sequence that fits the run.

From such an entry the full interpreter and its ordinary restriction
see the same ends at every fuel, so the modes, which walk the ordinary
rules, cover the full run with memory.
:::

:::readable Koan.Gpu.observedRuns_of_memEnd (pin := Koan.Func.observedRuns) (fingerprint := "10798182139276214895")
*Theorem.* For an entry from which no assembly is reachable, each return
and each UB other than the two world-free stand-ins that a mode reports
also occurs in the spec's traced runs, with an empty trace. The memory
path producing it never reached a declaration call or volatile access.
The matching traced path makes the same choices and sees the same memory
at a return.
:::
