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

:::moduleDocs (fingerprint := "12894662728356700065")
:::

:::readable Koan.resultSlots Koan.enterArgs Koan.slotAt Koan.leaveResults (pin := Koan.DialectDenote) (fingerprint := "4462937725459005552")
*Definition: the places of a signature, in order.* A call does what its
dialect's
{ref "The-koan-specification--Execution--Effects-and-op-semantics"}[semantics]
says at each place of its callee's signature, one place after another.
Let $`\mathit{as}_1, \mathit{as}_2, \dots` be the attributes of the places,
one list for each.

* The _slots_ of the results of the types $`r_1, \dots, r_k` run
  $`\mathrm{resultSlot}(\mathit{as}_j, r_j)` for each $`j` in order, and
  end with the list of what each gave: a slot, with its type, or none.
* What the callee _receives_ for the arguments $`w_1, \dots, w_n` runs
  $`\mathrm{enterArg}(\mathit{as}_i, t_i, v_i)` for each $`w_i = (t_i, v_i)`
  in order, and ends with the list of what each gave, at its type. Past the
  last list of attributes, the arguments are given as they are.
* The call's _results_ for the values $`w_1, \dots, w_k` that the callee
  returns, given the slots, run
  $`\mathrm{leaveResult}(\mathit{as}_j, r_j, \mathit{slot}_j, v_j)` for each
  $`w_j = (r_j, v_j)` in order, where $`\mathit{slot}_j` is the $`j`th slot
  when it is one of the type $`r_j`, and none otherwise.

Each keeps the type of its place, so the arguments that the callee receives
have the types of the call's, and the call's results those of the values
that the callee returns.
:::

:::readable Koan.Func.callBody Koan.Func.tailBody (pin := Koan.Func.bindParams) (pin := Koan.inFrame) (fingerprint := "3833760731989002363")
*Definition: what a call does once its callee is entered.* Let the
callee $`g` have the parameter attributes $`\mathit{pa}^*`, the results
$`r^*` with the attributes $`\mathit{ra}^*`, and the entry block $`o^*`,
and let the call pass the typed values $`w^*`. Given a way of running
ops, the call:

1. makes the slots of the results $`r^*` with the attributes
   $`\mathit{ra}^*`, in the frame where the call starts;
2. enters the callee's
   {ref "The-koan-specification--Execution--The-frame-effect"}[frame];
3. gives the callee what it receives for $`w^*` with the attributes
   $`\mathit{pa}^*`, the values $`u^*`;
4. runs $`o^*` in the environment that binds the parameters of $`g` to
   $`u^*`, in order;
5. when the run returns the values $`v^*` with $`k` steps left, gives the
   call's results for $`v^*`, with the slots of step 1, and returns them
   with the $`k` steps; when it runs out of fuel, so does the call;
6. leaves the callee's frame, or, when the callee made tail calls, the
   frame of the last of them, which kept it.

A slot is made in the frame where the call starts. The run of a function
and a callback that a world makes start where no koan function has a frame,
so a slot made there lives as long as the run. None of the steps takes
fuel.
A tail call's hop, `Func.tailBody`, runs only the argument places: in the
frame that replaces its caller's, each argument becomes what the callee
receives, and the callee's body runs on them; the call that began the
chain of tail calls holds the results' slots and gives its results (#260).
:::

:::readable Koan.Func.callWith (pin := Koan.Func.enter) (fingerprint := "920172959005781855")
*Definition: calling a function.* A call of a function $`g` of the module
on typed values $`w^*`, whose body runs by a given way of running ops,
first
{ref "The-koan-specification--Execution--The-parts-of-a-run"}[enters]
$`g` with $`w^*`: when the arguments do not fit, the call is stuck before
any memory changes. Otherwise it does what the call does once its callee is
entered, above, from the entry block that entering found.

The interpreter starts a callee in this one way wherever a call is not a
tail call: a call of a fixed or a picked symbol, a callback that an
interactive external call makes, and the run of a function. An external
call with a marked place has a frame of its own at the world
(`Func.extCallAwait`), and a declaration with no marked place runs as it
did before the hooks.
:::

:::readable Koan.Func.callWith_ok Koan.Func.callWith_error Koan.liftExcept_error_bind Koan.Func.callWith_bind (pin := Koan.Func.callWith) (fingerprint := "9327309221971226414")
*Theorems: the two ways a call goes.* In every lawful way of computing, a
call whose callee $`g` enters with $`w^*` into the ops $`o^*` is what the
call does once its callee is entered, from $`o^*`; a call whose callee does
not enter, for a reason $`s`, is stuck with $`s`, since an error followed
by anything is that error. So a call followed by $`k` is the callee's entry,
then what the call does once its callee is entered, then $`k`.
:::

:::readable Koan.HooksDefault Koan.HooksDefault.resultSlots_eq Koan.HooksDefault.enterArgs_eq Koan.HooksDefault.leaveResults_eq Koan.Func.callBody_defaults Koan.Func.tailBody_default Koan.Func.tailBody_defaults (fingerprint := "16363315053262749441")
*Definition and theorems: the defaults give the call that koan had before
them.* A dialect's places do the _default_ in a way of computing when
$`\mathrm{resultSlot}` makes no slot, and $`\mathrm{enterArg}` and
$`\mathrm{leaveResult}` give the value they are given, each with no effect.
Then the slots of any results are none, and the arguments that a callee
receives and the results that a call gives are the values themselves.

So, with the defaults, a call whose callee $`g` enters with $`w^*` into the
ops $`o^*` and the environment $`E` runs $`o^*` from $`E`, in a frame of
its own, and gives what they give: the call that the interpreter made
before it ran the places of a signature. Every dialect in the tree but a
test dialect keeps the defaults, and the run theorems that cannot yet
follow a hook ask for them; `docs/decisions/semantics-m1-call-hooks.md`
lists each, with the stage of #53 that removes it.
With the defaults, a tail call's hop is its callee's body run in a frame
of its own, on its arguments as they are, so from its entry environment
when it can be entered.
:::
