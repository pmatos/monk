import VersoManual
import Koan.Execution.TraceGuardInstances
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on guards that hold of every run, which renders
`Koan.Execution.TraceGuardInstances` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Guards that hold of every run: readable blocks" =>

:::moduleDocs (fingerprint := "10220220225714361952")
:::

:::readable Koan.TCfg.Guard.of_always Koan.TCfg.Guard.always Koan.TCfg.Guard.eq (pin := Koan.TCfg.Guard) (pin := Koan.EntersOnce) (fingerprint := "10597196010919842733")
*Theorems: guards of every pair and of equal pairs.* Where external calls
and operations always agree, the set of all pairs of configurations is a
guard when all black boxes accept every entry: each clause gives back the
source's step that it is handed. In one module whose calls enter their
callees in one way, as with the default hooks, the pairs of equal
configurations form a guard when every call and operation agrees with
itself and the refinement of values and of acts is reflexive: the source
takes the target's own step.
:::

:::readable Koan.Func.GuardedEntry Koan.Func.GuardedEntry.always Koan.Func.GuardedEntry.replacementAlways (pin := Koan.Func.TEnters) (fingerprint := "13737785904690995801")
*Definition and theorems: a guarded entry.* A function has a guarded entry
for two argument lists and traced states when some guard pairs each of the
source's entries into the function, after what the call does at the places
of its signature (#53), with each of the target's entries that it refines,
each in its new stack frame. The guard can depend on the input pair. If
entry fails there is no run from it to match. If external calls always
agree, all inputs admit the universal guard, and in a caller of a replaced
function the same guard also supplies an old-module guard for every
selected callee input.
:::
