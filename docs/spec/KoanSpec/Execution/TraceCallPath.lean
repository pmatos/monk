import VersoManual
import Koan.Execution.TraceCallPath
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on a traced call, one place at a time,
which renders `Koan.Execution.TraceCallPath` (ADR-2026-11-05-2012). Each
block explains declarations of that module and pins their fingerprint; the
build fails when the Lean changes under it.
-/

#doc (Manual) "A traced call, one place at a time: readable blocks" =>

:::moduleDocs (fingerprint := "6539636103997391501")
:::

:::readable Koan.TraceM.run_bind_leave (fingerprint := "3322261638881406927")
*Theorem: a traced run of ops, then the results a call gives.* Let a
traced computation $`x` be followed by what a call does with its end: a
run out of fuel stays out of fuel, and a return of $`v^*` with $`k` steps
left gives $`c(v^*)` and returns it with the $`k` steps. From the traced
state $`s`, the whole ends with $`e` exactly when $`x` ends with $`e` that
is not a return, or $`x` returns $`v^*` with $`k` steps, after the acts
$`t_3`, in the state $`s_3`, and $`c(v^*)` from $`s_3` hits UB after the
acts $`t`, and $`e` is that UB after $`t_3 \mathbin{+\!\!+} t`, or gives
$`w^*` after the acts $`t_4` in the state $`s_4`, and $`e` returns $`w^*`
with the $`k` steps after $`t_3 \mathbin{+\!\!+} t_4`, in $`s_4`.
:::

:::readable Koan.Func.TCallPath Koan.Func.traceCall_iff (pin := Koan.Func.traceCall) (fingerprint := "10177010767966426487")
*Definition and theorem: the ways a traced call ends.* Let a call of $`g`
on $`w^*` be entered at the ops $`o^*` of its entry block, in the traced
layer, from the traced state $`s`. It ends exactly in one of these ways,
each after the acts of every step before it:

* UB where the results get their slots, from $`s`;
* the slots $`\mathit{sl}^*` are made after the acts $`t_1`, in the state
  $`s_1`, and UB where the callee receives its arguments, from $`s_1` with
  a frame entered;
* the slots are made, the callee receives $`u^*` after the acts $`t_2`, in
  the state $`s_2`, and $`o^*` runs on $`u^*` from $`s_2` to an end that is
  not a return, with the frame left;
* as before, but $`o^*` returns $`v^*` with $`k` steps after the acts
  $`t_3`, in the state $`s_3`, and UB where the call gives its results for
  $`v^*`, given $`\mathit{sl}^*`, from $`s_3`;
* as before, but the call gives the results $`w^*` after the acts $`t_4`,
  in the state $`s_4`, and returns $`w^*` with the $`k` steps, after
  $`t_1 \mathbin{+\!\!+} t_2 \mathbin{+\!\!+} t_3 \mathbin{+\!\!+} t_4`, with
  the frame left.

It is the traced counterpart of the ways a call with memory ends.
:::

:::readable Koan.Func.callBody_traceRun_default Koan.Func.traceCall_iff_default (fingerprint := "16586755537501581285")
*Theorems: a traced call with the default places.* When a dialect's places
do the default in the traced layer, what a call does once its callee is
entered, from the traced state $`s`, ends exactly as the callee's body
does from $`s` with a frame entered, each end with the frame left; and so
does a traced call of $`g`, entered at the ops $`o^*` with the environment
$`E`, end as $`o^*` from $`E`.
:::
