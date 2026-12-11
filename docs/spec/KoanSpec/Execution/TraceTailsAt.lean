import VersoManual
import Koan.Execution.TraceTailsAt
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on a traced tail call and its callee, which renders
`Koan.Execution.TraceTailsAt` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "A traced tail call and its callee: readable blocks" =>

:::moduleDocs (fingerprint := "18232275943374473656")
:::

:::readable Koan.TraceM.run_inTail (pin := Koan.MonadFrame) (fingerprint := "2422743192088526314")
*Theorem: a tail call's frame in the traced layer.* A proper tail call's
callee, in the traced layer, runs from the traced state with the caller's
frame left and a fresh one entered, and keeps that frame for the call that
began the chain to leave (ADR-2026-11-09-1553, #260).
:::

:::readable Koan.Func.traceTail Koan.Func.traceTail_iff Koan.Func.traceTail_iff_default Koan.Func.traceTail_eq_default Koan.Func.tailBody_traceRun_default (fingerprint := "5263310216017566728")
*Definition: a tail call's callee, traced.* The run of a tail call's
callee's ops in the traced layer, from the traced state $`s`, in its
caller's place.
A tail call's callee receives its arguments through their places, from the
traced state with its caller's frame left and a fresh one entered, and its
ops run on them; with the defaults, on the arguments as they are.
:::

:::readable Koan.Func.TTailsAt Koan.Func.TTailsAt.le Koan.Func.TTailsAt.up Koan.Func.TTailsAt.down Koan.Func.TTailsAt.at Koan.Func.TTailsAt.picked_of_lt (fingerprint := "995032363131759050")
*Definition and theorems: the call that a traced tail call makes.* The
tail call $`o` of $`f`, on its operands, from the traced state $`s`, with
$`n` steps left after its own, calls the symbol $`s'` on the arguments
$`a^*` with $`n'` steps left for the callee, from the traced state $`s_1`,
after the acts $`t_0`: a callee that $`o` names, on its operands, from
$`s`, with the steps that $`o` leaves, after no act; or one that its rule
picks, with one step fewer, from the traced state and after the acts the
rule ends with, when the rule picks a symbol the module can tail-call.

So a tail call leaves its callee at most the steps its op leaves, and at
least all but one; with $`j` more steps after its op it leaves its callee
$`j` more, and with $`j` fewer it makes the same call with $`j` fewer,
unless its callee is picked and no step is left for the call. It makes the
same call at every budget at which its op leaves the call the same steps,
and it picks its callee when it leaves the callee fewer steps than its op
does.
:::
