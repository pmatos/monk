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

:::moduleDocs (fingerprint := "6490681705504411531")
:::

:::readable Koan.TCfg.Next Koan.TCfg.Next.move (fingerprint := "12313725663274135856")
*Definition: a step of a frame.* A configuration goes on, by a step that
stays in its frame, to another, after the marked trace $`t` and with $`F`
steps of fuel: an op by its own rule, with one of its outcomes; a call of
an external declaration, with one of the external-call rule's outcomes; a
terminator that jumps; or a call whose callee returns at the budget $`U`,
with $`U + \delta + 1` steps of fuel, where $`\delta` is the steps that the
call takes before its callee's. These are the moves other than entering a
callee.

*Theorem.* A step of a frame is a move.
:::

:::readable Koan.TCfg.Next.tAllowed (fingerprint := "17732810549182449283")
*Theorem: the step, then the path.* When a step of a frame goes from
$`c` to $`c_1` after acts that the target's $`t'` refine, each path of the
target that $`c_1`'s run allows, after $`t'`, is allowed by $`c`'s run:
the step, then the path, with the step's fuel added to the budget and, for
a callee that returns, its steps left added to the return's.
:::

:::readable Koan.TCfg.Matched (fingerprint := "8458110514633125811")
*Definition: matched configurations.* The source's configuration is matched
with the target's when both run the same ops of the same function, from
an environment and a traced state that the target's refine.
:::

:::readable Koan.TCfg.Guard Koan.TCfg.Guard.of_always Koan.TCfg.Guard.always Koan.TCfg.Guard.eq (fingerprint := "17520913635299706547")
*Definition: a guard.* A guard of the source module $`M` and the target
module $`M'`, is a set $`G` of pairs of configurations with four requirements:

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
  source has such a call whose entry into the callee is paired with the
  target's in $`G`. At a different callee the selected source call meets
  the old callee's black-box entry condition;
* when the target calls an external declaration, and the source calls it
  in the same way, the source has such a call where the two agree.

The call clauses apply after the interpreter dispatches the operation as
a call. An unknown symbol or mismatching declaration signature stops there.

No clause says that the source has a step: each says only which of its
steps to take.

*Theorems.* Where external calls and operations always agree, the set of all pairs is
a guard when all black boxes accept every entry. In one module, when every call and operation agrees with
itself, the pairs of equal configurations form a guard, when the
refinement of values and of acts is reflexive: the source takes the
target's own step.
:::

:::readable Koan.Func.GuardedEntry Koan.Func.GuardedEntry.always Koan.Func.GuardedEntry.replacementAlways (fingerprint := "17946705680026363024")
*Definition.* A function has a guarded entry for two argument lists and
traced states when some guard contains its two successful entries, each in
its new stack frame. The guard can depend on the input pair.

*Theorems.* If external calls always agree, all inputs admit the universal
guard. In a caller of a replaced function the same guard also supplies an
old-module guard for every selected callee input.
:::
