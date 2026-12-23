import VersoManual
import Koan.Execution.TraceFollowBox
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on a black box whose callee diverges in the target, which renders
`Koan.Execution.TraceFollowBox` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "A black box whose callee diverges in the target: readable blocks" =>

:::moduleDocs (fingerprint := "2644520428887419099")
:::

:::readable Koan.TCfg.Allows.callBox Koan.TCfg.Allows.tailBox (pin := Koan.TCfg.Allows) (fingerprint := "6414723981244731088")
*Theorems: a black box whose callee diverges.* The one case of following a
target's run where the source does not follow it by a move is a call or a
tail call of a black box whose callee diverges in the target. The target's
callee then shows its stream at every budget from one of its entries, so
its traced runs diverge, and the black box gives the source's callee UB, or
divergence whose stream the target's refines, which the source's call
shows at every budget too, after the call's acts. That needs hooks that
show nothing and every path of every op to show one step. A black box
speaks only of whole calls, from the traced state the call starts in; a
tail call's callee, from the traced state with its caller's frame left, is a call's only when the places of the functions that run do the
default, which the tail case asks for, or for
there being no black box, until #293 lets a black box speak of tail calls.
:::
