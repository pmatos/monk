import VersoManual
import Koan.Execution.CallPlacesSet
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on where a call starts its callee, in the
set monad, which renders `Koan.Execution.CallPlacesSet`
(ADR-2026-11-05-2012). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Where a call starts its callee, in the set monad: readable blocks" =>

:::moduleDocs (fingerprint := "5226287577559305781")
:::

:::readable Koan.Func.callBody_setM Koan.Func.callBody_setM_default Koan.Func.tailBody_setM Koan.Func.tailBody_setM_default Koan.Func.callWith_run Koan.Func.callWith_bind_run (pin := Koan.Func.callBody) (fingerprint := "16780277875168514639")
*Theorems: a call in the set monad.* In the
{ref "The-koan-specification--Execution--Outcomes-and-behaviours"}[set monad]
a frame changes nothing, so once its callee is entered a call makes its
result slots, gives the callee its arguments, runs the body and gives the
call's results, in that order; with the defaults, it is the run of the
body. A call may end with $`e` exactly when its callee enters and what it
does once its callee is entered may end with $`e`, or its callee does not
enter and $`e` is that stuck path. A call followed by $`k` may end in a way
$`e` that is not stuck exactly when its callee enters and what it does
then, followed by $`k`, may end with $`e`.
A tail call's hop in the set monad gives its callee its arguments and runs
its body; with the defaults, it is the run of the body.
:::

:::readable Koan.enterArgs_types Koan.leaveResults_types Koan.NoStuck.callBody Koan.Func.callBody_exhausted Koan.NoStuck.tailBody Koan.Func.tailBody_exhausted (fingerprint := "537956691994602783")
*Theorems: types, stuck paths and fuel.* In the set monad the arguments
that a callee receives have the types of the call's, and the results that a
call gives the types of the values its callee returns. So what a call does
once its callee is entered has no
{ref "The-koan-specification--Execution--Reading-a-run-path-by-path"}[stuck path]
when its callee's body has none on any arguments of the call's types, since
the places neither check a type nor are stuck. And a call runs out of fuel
only where its callee's body does: when every run of one way of running a
body that runs out of fuel is a run of another that does, every such run of
the call by the first is one by the second.
The same holds of a tail call's hop.
:::

:::readable Koan.HooksTotal.resultSlots Koan.HooksTotal.enterArgs Koan.HooksTotal.leaveResults Koan.HooksTotal.of_default Koan.HasPath.callBody Koan.HasPath.tailBody (pin := Koan.HooksTotal) (fingerprint := "7314330088524100247")
*Theorems: a call has a path.* When a dialect's places are
{ref "The-koan-specification--Execution--Fuel-and-progress"}[total], each
of $`\mathrm{resultSlot}`, $`\mathrm{enterArg}` and $`\mathrm{leaveResult}`
having some way to end on every input, making a call's slots, giving its
callee its arguments and giving its results each have a way to end. The
defaults are total. So what a call does once its callee is entered has a
path when its places are total and its callee's body has a path on any
arguments of the call's types.
So does a tail call's hop.
:::
