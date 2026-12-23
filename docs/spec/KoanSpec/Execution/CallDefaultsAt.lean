import VersoManual
import Koan.Execution.CallDefaultsAt
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the defaults at the places of one
function, which renders `Koan.Execution.CallDefaultsAt`
(ADR-2026-11-05-2012). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "The defaults at the places of one function: readable blocks" =>

:::moduleDocs (fingerprint := "16138577787935951663")
:::

:::readable Koan.Func.HooksDefaultAt Koan.Module.HooksDefaultOn Koan.Module.HooksDefaultOn.func Koan.Module.HooksDefaultOn₂ Koan.HooksDefault.at Koan.HooksDefault.on Koan.HooksDefault.on₂ (pin := Koan.HooksDefault) (fingerprint := "17643404314763449762")
*Definition: the defaults at one function's places.* In a way of computing,
the places of a function $`g` do the _default_ when, for each list of
attributes $`\mathit{as}` of a result of $`g`,
$`\mathrm{resultSlot}(\mathit{as}, t)` makes no slot, whatever the type
$`t`, and $`\mathrm{leaveResult}(\mathit{as}, t, \mathit{slot}, v)` gives
$`v`, and, for each list of attributes of a parameter of $`g`,
$`\mathrm{enterArg}(\mathit{as}, t, v)` gives $`v`, each with no effect.
They do so at every function of a module $`M` when they do at each
function in $`M`'s list, so at the function that any symbol of $`M` names;
and at every function of two modules when they do at every function of each.

When a dialect's places do the default everywhere, they do so at the
places of every function, of every module and of every two modules. A
dialect whose places act only at marked attributes, such as the core's
`byval` and `sret` (#53), does the default at a function with no marked
place, though not everywhere.
:::

:::readable Koan.resultSlots_eq_at Koan.enterArgs_eq_at Koan.leaveResults_eq_at Koan.Func.callBody_defaults_at Koan.Func.tailBody_default_at Koan.Func.tailBody_defaults_at (pin := Koan.Func.callBody) (pin := Koan.Func.tailBody) (fingerprint := "2136823144867620580")
*Theorems: a function whose places do the default is called as before the
places.* Where each place of a list does the default, the slots of
results made at those places are all made at once with no effect; and the
arguments a callee receives, and the results a call gives, at those
places, are the values themselves.

So a call of a function $`g` whose places do the default, entering with
the values $`w^*` into the ops $`o^*` and the environment $`E`, runs
$`o^*` from $`E` in a frame of its own and gives what they give, as with
the default places everywhere. A tail call of $`g` runs its callee's body
in its caller's frame on the arguments as they are, so from its entry
environment when it can be entered.

The theorems that compare a tail call that reaches a black box with a call
ask for this at the functions that the call and the tail call run, not of
the dialect: a black box speaks only of whole calls, so its call must give
the same results as the chain of tail calls until #293 lets it speak of a
tail call.
:::
