import VersoManual
import Koan.Execution.MemoryCalleeAllowed
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on a callee's return or UB with memory, allowed, which renders
`Koan.Execution.MemoryCalleeAllowed` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "A callee's return or UB with memory, allowed: readable blocks" =>

:::moduleDocs (fingerprint := "18120376889507339186")
:::

:::readable Koan.MemMonotoneOps Koan.Func.MemOpsMonotone Koan.Func.MemOpsMonotone.enter Koan.Func.MemOpsMonotone.jump (pin := Koan.OpMemMonotone) (fingerprint := "13609783195118389838")
*Definitions and theorems: ops monotone with memory.* A list of ops is
monotone with memory when each of its ops that calls no
function is
{ref "The-koan-specification--Memory--Monotonicity-with-memory"}[monotone]
in the semantics in the state layer, and each whose callee is picked has a
monotone rule to pick it there; a function is when the ops of each of
its blocks are. A run of such a function starts at the ops of one of its
blocks, and a jump goes to the ops of one of its blocks, so they are
monotone with memory too.
:::

:::readable Koan.MemTailCase Koan.MemTailCase.of_or Koan.MemTailCase.of_or_at Koan.MemTailCase.mono (fingerprint := "9307648830104041046")
*Definition and theorems: how runs are related.* The target's runs are
related to the source's by their memories once mapped by $`F`: when the
hooks do the default at the places of both modules' functions, $`F` leaves
the innermost frame; when every call names the same function in both
modules, $`F` is the identity. A tail call's callee keeps its frame, which
the call that began the chain of tail calls leaves (#53's stage 3b), and a
black box speaks only of the memories after a call's frame is left. Either
interim hypothesis of a tail call gives such an $`F`, and each keeps
refinement; the first, with the default at the places of the function that
runs too, gives what a call of that function needs: that its places do the
default when $`F` leaves the frame.
:::

:::readable Koan.Func.memCall_allowedOut Koan.Func.memTail_allowedOut (pin := Koan.MemAllowedOut) (pin := Koan.MemTailCase) (fingerprint := "9022889021263747605")
*Theorem: a call, allowed from its body.* A return or UB of a call in the
target is allowed by the call in the source when its body's is once the
memories are mapped by $`F`. When the callee's places do the default, the call's memories
are its body's with the callee's frame left, which is $`F`; when $`F` is
the identity, the call's places are monotone.
A tail call of the same function in both modules is allowed in the same
way when the places are monotone with memory.
:::

:::readable Koan.MemCallsRefined.callee_allowed Koan.MemCallsRefined.tail_callee_allowed (pin := Koan.MemCallsRefined) (pin := Koan.MemAllowedOut) (pin := Koan.MemTailCase) (fingerprint := "13289490822410454977")
*Theorems: a callee's return or UB, allowed.* In modules whose calls
refine, a return or UB of a call's callee in the target, in its frame,
entered on arguments and from memories that refine the source's, is
allowed by the source's callee in its frame: the same function, by the
induction, or a black box. A return or UB of a tail call's callee in the
target is allowed by the source's callee once the memories are mapped by
$`F`, when the places are monotone with memory: the same function, by the
induction, from the memories with the caller's frame left and a fresh one
entered, which keeps refinement; or,
when the places of both modules' functions do the default, a black box, whose call from the memories with the
caller's frame left is the tail call's callee with its frame then left.
The human ruled on #260 on 2026-12-09 that a tail call of a black box keeps
this interim hypothesis; #293 tracks a black box's statement of a tail run.
:::
