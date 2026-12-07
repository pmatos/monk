import VersoManual
import Koan.Execution.TracePaths
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on paths of the interpreter in the traced layer, which renders
`Koan.Execution.TracePaths` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Paths of the interpreter in the traced layer: readable blocks" =>

:::moduleDocs (fingerprint := "10482381563626233749")
:::

:::readable Koan.TraceEnd.NotStuck Koan.TraceEnd.NotStuck.of_after Koan.TraceEnd.NotStuck.after Koan.TraceEnd.notStuck_error Koan.TraceEnd.notStuck_ok Koan.TraceEnd.Allows.notStuck (fingerprint := "13630980865821436322")
*Definition: a way of ending that is not stuck.* A way that a computation of
the interpreter ends in the traced layer is not stuck when it is UB or a
value. One that is not stuck after a trace is not stuck before it, and
one that is not stuck is not stuck after a trace. A way
of ending that allows another is not stuck when the relation on what they
give relates no stuck path to anything.
:::

:::readable Koan.TraceM.run_except_bind Koan.TraceM.run_except_pure Koan.TraceM.run_liftExcept Koan.TraceM.run_lift (fingerprint := "18327312373473805586")
*Theorems: the interpreter's building blocks.* A sequence $`x \mathbin{>\!\!>\!\!=} f`
of the interpreter ends, from $`s`, in one of three ways: $`x` ends with
the value $`a` after the trace $`t` in $`s'`, and $`f(a)` ends from $`s'`,
after $`t`; or $`x` ends stuck, and so does the sequence, after $`x`'s
trace; or $`x` hits UB, and so does the sequence. `pure` and a check end at
once with what they hold, showing nothing. A computation of the traced
layer that the interpreter runs ends as it does, and is never stuck.
:::

:::readable Koan.TraceM.run_lift_bind Koan.TraceM.run_liftExcept_bind Koan.TraceM.run_stuck Koan.Func.callWith_traceRun Koan.Func.callWith_bind_traceRun (fingerprint := "7420806570097064539")
*Theorems: what follows a lifted computation or a check.* A path of a
lifted computation, then $`g`, goes on by $`g` from one of its results
after its acts, or ends where it hits UB. A path of a check, then $`g`,
that is not stuck goes on from the value the check holds, from the same
traced state; a check that fails has no path that is not stuck. So a
path of a {ref "The-koan-specification--Execution--Where-a-call-starts-its-callee"}[call], alone or
then $`g`, that is not stuck enters the callee, and goes on as the callee's
body run in a frame of its own, then $`g`.
:::
