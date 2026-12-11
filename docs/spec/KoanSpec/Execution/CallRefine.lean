import VersoManual
import Koan.Execution.CallRefine
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on a call with hooks, refined, which
renders `Koan.Execution.CallRefine` (ADR-2026-11-05-2012). Each block
explains declarations of that module and pins their fingerprint; the build
fails when the Lean changes under it.
-/

#doc (Manual) "A call with hooks, refined: readable blocks" =>

:::moduleDocs (fingerprint := "16289434635790215023")
:::

:::readable Koan.HooksMonotone.enterArgs Koan.HooksMonotone.leaveResults Koan.HooksMonotone.of_default (pin := Koan.HooksMonotone) (fingerprint := "15220041391765450095")
*Theorems: the places in order, refined.* Let a dialect's places be
{ref "The-koan-specification--Execution--Poison-classes"}[monotone]: on a
value that refines $`x`, every way $`\mathrm{enterArg}` may give it, and
every way $`\mathrm{leaveResult}` may give it with a slot, is allowed by a
way it may give $`x`, with the same slot. Then, for lists of values
$`w^*` and $`w'^*` where each $`w'_i` refines $`w_i`, every way a callee
may receive $`w'^*` is allowed by a way it may receive $`w^*`: UB, or
arguments that the target's refine. Likewise every way a call may give
$`w'^*` as its results, with given slots, is allowed by a way it may give
$`w^*` with the same slots. Each is a sequence of the places, and each
place keeps the refinement or lets the source hit UB first. A dialect
whose places are the defaults has monotone places: each gives back the
value it is given, so the target's value refines the source's.
:::

:::readable Koan.Allowed.of_someUB (pin := Koan.Allowed) (pin := Koan.SomeUB) (fingerprint := "17009756737119565501")
*Theorem: UB allows every path.* Let $`S` be a source, a run of ops at
every budget. If $`S` hits UB at some budget, $`S` allows every end.
:::

:::readable Koan.Allowed.callOps Koan.Allowed.imp Koan.Allowed.tailOps (pin := Koan.Func.callOps) (fingerprint := "5232973121269578221")
*Theorem: a call, refined.* Let the dialect's places be monotone, and let
$`g` be a function with the entry block $`o^*`. Suppose that, for any
environments $`E` and $`E'` where $`E'` refines $`E`, every end of $`o^*`
from $`E'` in the target module is allowed by the runs of $`o^*` from $`E`
in the source. Then, for arguments $`w'^*` that refine $`w^*`, every end of
what the call of $`g` on $`w'^*` does once $`g` is entered in the target is
allowed by what the call on $`w^*` does in the source:

* both make their result slots by the same computation on no operand, so
  the source can make the target's slots;
* the source's callee receives arguments that the target's refine, or the
  source hits UB;
* the source's body, on the environment that binds those arguments,
  allows the target's;
* the source's call gives results that the target's refine, with the same
  slots, or the source hits UB.
A path allowed by one run is allowed by any run that has its paths; and a
tail call's hop in the target is allowed by the source's when the places
are monotone and the callee's body in the target is allowed by the
source's on arguments that refine the source's.
:::
