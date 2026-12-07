import VersoManual
import Koan.Execution.TraceAhead
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on more fuel in the traced layer, which
renders `Koan.Execution.TraceAhead` (ADR-2026-11-05-2012). Each block
explains declarations of that module and pins their fingerprint; the build
fails when the Lean changes under it.
-/

#doc (Manual) "More fuel, in the traced layer: readable blocks" =>

:::moduleDocs (fingerprint := "11658833817258751124")
:::

:::readable Koan.TraceEnd.Done Koan.TraceEnd.addLeft Koan.TraceEnd.Done.notStuck Koan.TraceEnd.Done.of_after Koan.TraceEnd.Done.addLeft Koan.TraceEnd.addLeft_zero Koan.TraceEnd.addLeft_after Koan.TraceEnd.addLeft_exit Koan.TraceEnd.Done.of_exit Koan.TraceEnd.addLeft_exitEnter Koan.TraceEnd.Done.of_exitEnter (fingerprint := "517030138824168735")
*Definitions: done, and more steps left.* A way of ending of a traced run
of ops is _done_ when it is a return or UB; running out of fuel and being
stuck are not. $`e + j` is $`e` with $`j` more steps left when it is a
return, and $`e` otherwise.

*Theorems.* A way of ending that is done is not stuck, and is done before
a trace when it is after it; more steps left keep it done. No more steps
left leave a way of ending as it is. Adding steps left commutes with a
trace before and with leaving a frame, and a way of ending done once a
frame is left is done in it.
The same holds of a tail call's leaving a frame and entering an empty one:
adding steps left commutes with it, and a way of ending done after it is
done before.
:::

:::readable Koan.Func.traceOps_up Koan.Func.traceCall_up Koan.Func.traceCall_up_of (fingerprint := "710175085631701440")
*Theorem: more fuel keeps a return and UB.* In every traced layer, from the
same environment and traced state, each path $`e` of a run of ops at the
budget $`n` that is done is the path $`e + j` of the run at $`n + j`: a
return with the same values, acts and traced state, leaving $`j` more
steps, or UB after the same acts. So it is of a callee's ops in a call's
frame.

So it is of what a traced call does once its callee is entered, when the
same holds of its callee's ops: the places of a signature take no fuel.
:::
