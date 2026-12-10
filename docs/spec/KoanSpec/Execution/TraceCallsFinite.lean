import VersoManual
import Koan.Execution.TraceCallsFinite
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on finitely many calls and tail calls, which renders
`Koan.Execution.TraceCallsFinite` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Finitely many calls, and tail calls: readable blocks" =>

:::moduleDocs (fingerprint := "14719019020820341774")
:::

:::readable Koan.Act.agrees_actsOf_append (fingerprint := "12123677238496590204")
*Lemma.* Acts that agree with an answer stream, the first of them a
call's, are the call's acts agreeing with it, then the rest agreeing with
it after them.
:::

:::readable Koan.Func.TCallsAt.finite (fingerprint := "8602807170557086939")
*Theorem: finitely many calls of an op.* When every op that runs by its
own rule, every external call and every rule that picks a callee has
finitely many outcomes, given the world's answers, an op calls, on its
operands and from a traced state, finitely many symbols on finitely many
arguments, after finitely many steps and acts that agree with an answer
stream, from finitely many traced states: one callee when it names it, and
one for each outcome of the rule that picks it otherwise.
:::

:::readable Koan.Func.TTailsAt.finite (pin := Koan.Func.TTailsAt) (fingerprint := "16281812073643964942")
*Theorem: finitely many tail calls of an op.* Under the same hypothesis, a
proper tail call calls, on its op's operands and from a traced state,
finitely many symbols on finitely many arguments, after finitely many steps
and acts that agree with an answer stream, from finitely many traced
states: one callee when its op names it, and one for each outcome of the
rule that picks it otherwise.
:::
