import VersoManual
import Koan.Execution.LiftAgree
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on computations that keep the memories, which renders
`Koan.Execution.LiftAgree` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Computations that keep the memories: readable blocks" =>

:::moduleDocs (fingerprint := "4754035934230350065")
:::

:::readable Koan.Memory.Memories.Settled Koan.Memory.Memories.settled_enter (fingerprint := "10889542119771191632")
*Definition: settled memories.* The memories $`S` are _settled_ when
leaving the innermost frame and entering a fresh one gives them back:
$`\mathrm{enter}(\mathrm{exit}(S)) = S`. They are so inside a call whose
innermost frame holds no allocation.

*Theorem.* Entering a call settles the memories: $`\mathrm{enter}(S)` is
settled for all $`S`.
:::

:::readable Koan.Agrees (fingerprint := "9094618034484616130")
*Definition: agreeing computations.* A computation $`x` of the
interpreter in the
{ref "The-koan-specification--Memory--The-state-layer"}[state layer] over
the set monad _agrees_ with a computation $`y` of the set monad from the
memories of which $`P` holds when, from each such $`S`, $`x` ends as $`y`
does and keeps the memories:
$`x(S) = \mathrm{map}_{r \mapsto (r, S)}(y)`.
:::

:::readable Koan.Agrees.lift Koan.Agrees.pure Koan.Agrees.ofExcept Koan.Agrees.bind (pin := Koan.Agrees) (fingerprint := "16498882900299110513")
*Theorems: agreement goes through the interpreter's steps.* The lift of a
computation of the set monad agrees with it; a computation that returns at
once, or that cannot touch the memories, agrees with itself; and
$`x \mathbin{>\!\!>\!\!=} k` agrees with $`y \mathbin{>\!\!>\!\!=} k'` when
$`x` agrees with $`y` and each $`k(a)` with $`k'(a)`, since $`x` keeps the
memories, so $`k(a)` starts from those $`P` holds of.
:::

:::readable Koan.Agrees.inFrame Koan.Agrees.inTail (pin := Koan.Agrees) (pin := Koan.Memory.Memories.Settled) (fingerprint := "17862231408454677892")
*Theorem: agreement goes through a call's frame.* When $`x` agrees with
$`y` from settled memories, $`\mathrm{frame}(x)` agrees with
$`\mathrm{frame}(y)` from any memories: entering the frame settles them,
and leaving it gives back the memories the call started from.

*Theorem: and through a tail call.* When $`x` agrees with $`y` from
settled memories, so does $`\mathrm{tail}(x)` with $`\mathrm{tail}(y)`:
leaving the caller's frame and entering a fresh one leaves settled
memories as they are (ADR-2026-11-09-1553).
:::
