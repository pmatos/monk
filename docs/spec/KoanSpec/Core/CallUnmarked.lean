import VersoManual
import Koan.Core.CallUnmarked
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on functions with no copy marker, which renders `Koan.Core.CallUnmarked`
(ADR-2026-11-05-2012). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Functions with no copy marker: readable blocks" =>

:::moduleDocs (fingerprint := "14411512175593657774")
:::

:::readable Koan.Core.copyFree Koan.Core.copyFree_param Koan.Core.copyFree_result (fingerprint := "2287848298479628459")
*Definition: a function with no marker.* A function $`g`, of the core or
of a dialect that keeps the core's markers, is _copy free_ when none of
the attribute lists of its parameters or results holds a marker of a
copy: neither `byval(@L)` nor `sret(@L)`.
:::

:::readable Koan.Core.noEffects_of_unmarked Koan.Core.signatureEffects_of_copyFree (fingerprint := "697117757469035105")
*Theorems: unmarked places declare nothing.* A place with no marker of a
copy declares no effect, so a copy-free core function's places declare
none, and its summary of effects is that of its ops alone.
:::

:::readable Koan.Core.hooksDefaultAt_of_copyFree Koan.Core.memHooksDefaultOn (fingerprint := "14062670795316301476")
*Theorems: a copy-free function's places do the default.* In every way of
computing that runs the core's rules with memory, the places of a
copy-free function do the default; so, wherever a run names the core's
memories, the core does the default with memory at the places of each
function of a list of copy-free functions. The theorems that replace a
callee where a tail call may reach a black box ask this of the module's
functions until a black box can speak of a tail call (#293).
:::
