import VersoManual
import Koan.Execution.TraceReplace
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on congruence in the callee over traced
runs, returns and UB, which renders `Koan.Execution.TraceReplace`
(ADR-2026-11-05-2012). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Congruence in the callee over traced runs: returns and UB: readable blocks" =>

:::moduleDocs (fingerprint := "15870153842925601266")
:::

:::readable Koan.Func.traceRuns_ret_iff_from Koan.Func.traceRuns_ub_iff_from (fingerprint := "2798863746177018955")
*Theorems: from the memories a run starts with.* A return of a function's
traced runs, seen at its end, is a return of its traced runs from the
memories that hold $`L`'s starting allocations, with nothing escaped, its values, the memories and escaped allocations of
the traced state it ends in, and the global roots named by $`L`. UB keeps the same marked trace.
:::

:::readable Koan.Func.traceRuns_calls_ret_allowed Koan.Func.traceRuns_calls_ub_allowed (fingerprint := "15102687438939985402")
*Theorems: returns and UB of the traced runs.* Suppose calls in the target
refine those in the source, with black boxes accepting every refining input
pair. The operations of the caller and all source functions are monotone in
the traced layer, including unconditional monotonicity of external calls,
and the dialect's hooks meet their laws and do the default at the places of
$`f` and of both modules' functions wherever a tail call reaches a black
box (#293).
Then on arguments $`\vec{v} \sqsubseteq \vec{v}'`, a poison by any value, each
$`\mathsf{ret}~t'~o'` of the traced runs of $`f` in $`M'` is allowed by
UB after a refined prefix of $`t'`, or by some $`\mathsf{ret}~t~o` in $`M`
with $`t \sqsubseteq t'` and $`o \sqsubseteq o'`, when refinement of values
is transitive: memories that refine others, with the same exported bindings and the same allocations
escaped, give ends that refine each other. Each $`\mathsf{ub}~t'~r'` is
allowed by UB after a refined prefix of $`t'`.
:::

:::readable Koan.Module.replaceBody_traceCallsRefined (fingerprint := "5759132178363805167")
*Theorem: replacing a callee's body gives calls refined.* Let the symbols
of $`M` be unique, every op with no callee of its
functions be monotone in the traced layer, and external calls be monotone
under their chosen agreement. Let every op and every
external call have finitely many outcomes given the world's answers, and
refinement of values and of events
be transitive, and the dialect's hooks meet their laws. Replace the body of its function $`g` by $`b`, so that
$`g`, run in the new module $`M'` from given traced states, refines $`g`
in $`M`. Then $`M'` runs each call in the traced layer as $`M` does: $`g`
is a traced black box, since $`g` on $`(\vec{v}, s)` is refined by $`g`
on $`(\vec{v}', s')` in the old module by the guard for this selected call.
Its behaviour on that second input is refined by the new $`g`, by the replacement hypothesis at that very input.
Every other lookup gives the same function in both modules.
:::
