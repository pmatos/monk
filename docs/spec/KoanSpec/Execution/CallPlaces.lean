import VersoManual
import Koan.Execution.CallPlaces
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on where a call starts its callee,
which renders `Koan.Execution.CallPlaces` (ADR-2026-11-05-2012). Each
block explains declarations of that module and pins their fingerprint;
the build fails when the Lean changes under it.
-/

#doc (Manual) "Where a call starts its callee: readable blocks" =>

:::moduleDocs (fingerprint := "10731320737445798751")
:::

:::readable Koan.Func.callWith (pin := Koan.Func.enter) (pin := Koan.inFrame) (fingerprint := "17656113129084028232")
*Definition: calling a function.* A call of a function $`g` of the module
on typed values $`w^*`, whose body runs by a given way of running ops,
first
{ref "The-koan-specification--Execution--The-parts-of-a-run"}[enters]
$`g` with $`w^*`: when the arguments do not fit, the call is stuck before
any memory changes. It then runs the ops of the entry block of $`g`, in
the environment that binds its parameters, in a frame of its own, the
{ref "The-koan-specification--Execution--The-frame-effect"}[frame effect]
of the way of computing, and gives what they give.

The interpreter starts a callee in this one way wherever a call is not a
tail call: a call of a fixed or a picked symbol, a callback that an
interactive external call makes, and the run of a function.
:::

:::readable Koan.Func.callWith_ok Koan.Func.callWith_error Koan.liftExcept_error_bind Koan.Func.callWith_bind Koan.Func.callWith_run Koan.Func.callWith_bind_run Koan.Func.callWith_setM_ok (pin := Koan.Func.callWith) (fingerprint := "17407045006564888403")
*Theorems: the two ways a call goes.* In every lawful way of computing, a
call whose callee $`g` enters with $`w^*` into the ops $`o^*` and the
environment $`E` is the run of $`o^*` from $`E`, in a frame of its own; a
call whose callee does not enter, for a reason $`s`, is stuck with $`s`,
since an error followed by anything is that error. So a call followed by
$`k` is the callee's entry, then its body in a frame of its own, then $`k`.

In the
{ref "The-koan-specification--Execution--Outcomes-and-behaviours"}[set monad],
a call may end with $`e` exactly when its callee enters and its body may
end with $`e`, or its callee does not enter and $`e` is that stuck path. A
call followed by $`k` may end in a way $`e` that is not stuck exactly when
its callee enters and its body, followed by $`k`, may end with $`e`. A
frame changes nothing in the set monad, so a call whose callee enters is
the run of its body.
:::
