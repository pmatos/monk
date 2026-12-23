import VersoManual
import Koan.Execution.TraceGuard
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on guards, which renders
`Koan.Execution.TraceGuard` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Guards: the source path that a proof of refinement picks: readable blocks" =>

:::moduleDocs (fingerprint := "1115703361350854100")
:::

:::readable Koan.TCfg.Next Koan.TCfg.Next.move (fingerprint := "8318925094604284321")
*Definition: a step of a frame.* A configuration goes on, by a step that
stays in its frame, to another, after the marked trace $`t` and with $`F`
steps of fuel: an op by its own rule, with one of its outcomes; a call of
an external declaration, with one of the external-call rule's outcomes; a
terminator that jumps, and does not call; or a call whose callee returns at the budget $`U`,
with $`U + \delta + 1` steps of fuel, where $`\delta` is the steps that the
call takes before its callee's. These are the moves other than entering a
callee, in a frame or in its caller's place.

*Theorem.* A step of a frame is a move.
:::

:::readable Koan.TCfg.Matched (fingerprint := "8458110514633125811")
*Definition: matched configurations.* The source's configuration is matched
with the target's when both run the same ops of the same function, from
an environment and a traced state that the target's refine.
:::

:::readable Koan.TCfg.Guard (fingerprint := "8707701695165872794")
*Definition: a guard.* A guard of the source module $`M` and the target
module $`M'`, is a set $`G` of pairs of configurations with five requirements:

* when a nonterminator runs its own rule in both configurations, its
  operands and states in the selected pair satisfy its operation-specific
  agreement;

* when the target goes on by a step of its frame from a pair of $`G`, and
  the source has a step of its frame that ends matched with the target's,
  with acts that the target's refine, the source has such a step that ends
  in a pair of $`G`;
* when the target enters a callee that both modules run, and the source
  calls it on arguments that the target's refine, with acts that the
  target's refine and from a traced state that the target's refines, the
  source has such a call each of whose entries into the callee, after
  what the call does at the places of its signature (#53), is paired in
  $`G` with each of the target's entries that it refines. At a different
  callee the selected source call meets the old callee's black-box entry
  condition;
* when the target's proper tail call enters a callee that both modules
  run, and the source tail-calls it in the same way, the source has such
  a tail call each of whose entries into the callee, with the caller's
  frame left and a fresh one entered, is paired in $`G` with each of the
  target's entries that it refines. At a different callee the selected
  source call meets the old callee's black-box entry condition, from the
  states with the caller's frame left (ADR-2026-11-09-1553);
* when the target calls an external declaration, and the source calls it
  in the same way, the source has such a call where the two agree.

The call clauses apply after the interpreter dispatches the operation as
a call. An unknown symbol or mismatching declaration signature stops there.

No clause says that the source has a step: each says only which of its
steps to take.
:::
