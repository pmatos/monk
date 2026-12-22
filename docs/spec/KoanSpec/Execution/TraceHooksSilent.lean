import VersoManual
import Koan.Execution.TraceHooksSilent
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on places of a call that show nothing, which renders
`Koan.Execution.TraceHooksSilent` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Places of a call that show nothing: readable blocks" =>

:::moduleDocs (fingerprint := "10147369872587183685")
:::

:::readable Koan.Silent Koan.Silent.bindRelation (fingerprint := "15941129201617431882")
*Definition and theorem: a computation that shows nothing.* A computation
of the traced layer shows nothing when every path of it, from every state,
shows no act, whether it goes on or hits UB. `pure` shows nothing, and a
sequence of two that show nothing shows nothing, so showing nothing is a
relation that binding keeps.
:::

:::readable Koan.HooksSilent Koan.HooksSilent.of_default Koan.HooksSilent.places (pin := Koan.HooksDefault) (fingerprint := "15320214709176963165")
*Definition and theorems: places that show nothing.* What a call does at
each place of a signature (#53), making a result's slot, giving the callee
an argument and giving the call a result, shows nothing, on any path and
from any state. The default hooks show nothing, and the places of a whole
signature show nothing when each does. A run that enters callee after
callee forever shows nothing at all only when its places show nothing, so
the theorems on an endless chain of calls take this.
:::
