import VersoManual
import Koan.Execution.MemoryCallRefine
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on a call with memory, refined, which
renders `Koan.Execution.MemoryCallRefine` (ADR-2026-11-05-2012). Each
block explains declarations of that module and pins their fingerprint; the
build fails when the Lean changes under it.
-/

#doc (Manual) "A call with memory, refined: readable blocks" =>

:::moduleDocs (fingerprint := "2358503420460551028")
:::

:::readable Koan.Func.memCall_allowed (pin := Koan.Func.memCall) (pin := Koan.MemAllowed) (fingerprint := "4985506437769600816")
*Theorem: a call with memory, refined.* Let the dialect's places be
{ref "The-koan-specification--Memory--Monotonicity-with-memory"}[monotone with memory],
and let $`g` be a function with the entry block $`o^*`. Suppose that, from
any environments and memories that refine others, every end of $`o^*` in
the target module is
{ref "The-koan-specification--Memory--Calls-as-black-boxes___-with-memory"}[allowed]
by the runs of $`o^*` from those others in the source. Then, on arguments
$`w'^*` that refine $`w^*` and from memories $`S'` that refine $`S`, every
end of the call of $`g` on $`w'^*` from $`S'`, once $`g` is entered, in the
target, is allowed by the call of $`g` on $`w^*` from $`S` in the source.
Step by step, the source hits UB first or keeps up:

* both make their result slots by the same computation, so the source
  makes the target's slots, with memories that the target's refine;
* the source's callee receives arguments that the target's refine, with
  memories that the target's refine;
* the source's ops, on the environment that binds those arguments, allow
  the target's;
* the source's call gives results that the target's refine, with the same
  slots; and leaving the frame keeps the refinement of the memories.
:::
