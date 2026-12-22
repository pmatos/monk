import VersoManual
import Koan.Execution.TraceEnters
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on a traced call entering its callee, which renders
`Koan.Execution.TraceEnters` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "A traced call enters its callee: readable blocks" =>

:::moduleDocs (fingerprint := "18232821313158109965")
:::

:::readable Koan.Func.TEnters Koan.Func.TTailEnters Koan.EntersOnce (fingerprint := "3414907602365131177")
*Definitions: a call's entry.* A traced call of $`g` on arguments, from a
traced state, reaches its callee's ops after what it does at the places of
the callee's signature (#53): each result gets its slot, a frame is
entered, and the callee receives its arguments. The entry ends after the
acts these show, in a traced state from which the callee's ops run, on the
callee's environment of the arguments it received. A tail call leaves its
caller's frame, enters a fresh one, and its callee receives its arguments.
Calls enter their callees in one way when two entries of a call, or of a
tail call, on the same arguments and from the same state end in the same
state and environment.
:::

:::readable Koan.Func.traceCall_exh_iff Koan.Func.traceCall_zero_ne_ret Koan.Func.traceCall_of_enters_ub Koan.Func.traceTail_exh_iff Koan.Func.traceTail_of_enters_ub (fingerprint := "16019483505603550101")
*Theorems: a call's paths through its entry.* A traced call runs out of
fuel exactly where its callee's ops do, after one of its entries, its frame
then left; with no fuel it does not return; and UB of its callee's ops,
after an entry, is UB of the call. So for a tail call, whose frame its
callee keeps.
:::

:::readable Koan.Func.TEnters.eq_default Koan.Func.TEnters.default Koan.Func.TTailEnters.eq_default Koan.Func.TTailEnters.default Koan.EntersOnce.of_default (pin := Koan.HooksDefault) (fingerprint := "4238739399586363222")
*Theorems: the default entry.* With the default hooks, a call's entry
shows nothing and enters a frame, with the callee's environment of its
arguments as `Func.enter` binds them, and that entry is one; a tail call's
replaces its caller's frame. So with the default hooks calls enter their
callees in one way.
:::

:::readable Koan.Func.TEnters.silent Koan.Func.TTailEnters.silent Koan.Func.TEnters.ticks Koan.Func.TTailEnters.ticks Koan.Func.TCallsAt.ticks Koan.Func.TTailsAt.ticks (pin := Koan.HooksSilent) (pin := Koan.HooksNoStep) (fingerprint := "13466440023000528555")
*Theorems: the steps of an entry.* With hooks that show nothing, a call's
entry shows nothing, and with hooks that show no step it shows none; so for
a tail call's. The acts of a call before its callee show as many steps as
the call takes before its callee's, when every path of every op shows
exactly one step: none for a callee that its op names, the step of the rule
that picks the callee otherwise. So for a tail call.
:::
