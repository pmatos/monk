import VersoManual
import Koan.Execution.TraceReplaceDiverge
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on congruence in the callee over traced runs, divergence included, which renders
`Koan.Execution.TraceReplaceDiverge` (ADR-2026-11-05-2012). Each block explains declarations
of that module and pins their fingerprint; the build fails when the Lean
changes under it.
-/

#doc (Manual) "Congruence in the callee over traced runs, divergence included: readable blocks" =>

:::moduleDocs (fingerprint := "616606734621332331")
:::

:::readable Koan.Func.traceRuns_diverge_iff_from Koan.Func.traceRuns_reacts_iff_from Koan.Func.traceRuns_isRefinedBy_of_traceRunsFrom (fingerprint := "5187787292150347855")
*Theorems: from the memories a run starts with.* A function's traced runs
diverge silently after $`t`, or show the infinite trace $`T`, exactly when
its traced runs from the memories that hold $`L`'s starting allocations do:
the same paths run out of fuel. So, when refinement of values is
transitive, traced runs from those memories with nothing escaped that
refine others give traced runs, each return seen at its end,
that refine theirs.
:::

:::readable Koan.Func.traceRunsFrom_replaceBody_isRefinedBy_at Koan.Func.traceRunsFrom_replaceBody_isRefinedBy Koan.Func.traceRuns_replaceBody_isRefinedBy (fingerprint := "6622427654788370971")
*Theorems: congruence in the callee, divergence included.* For a dialect
whose ops show events, let the symbols of $`M` be unique, every op with no
callee of its functions be monotone in the traced
layer, and external calls be monotone under their chosen agreement. Let every op and every
external call have finitely many outcomes given the world's answers, and
refinement of values be reflexive and transitive and refinement of events
transitive, and the dialect's hooks meet their laws and do the default
at the places of the module's functions unless every lookup finds the
same function in both modules (#293). Replace the
body of its function $`g` by $`b`, so that $`g`, run in the new module $`M'`
on the same arguments and from the same traced state, refines $`g` in $`M`. For any
other function, require an entry guard on the input in question.
The guard selects a pair of inputs at each replaced callee for which the
old callee has its own guard in the old module. For the replaced function
itself the hypothesis applies directly. Then every such function $`f` of
$`M` is refined by its new version in $`M'`, over traced runs from given
traced states at each guarded input. Guarding all inputs gives whole-function
refinement. Guarding each argument vector at the initial state suffices for
traced runs with each return seen at its end: $`M'` runs
each call as $`M` does, by replacing a callee's body, and refinement when
calls are refined applies. A divergence of the new module, silent or with
acts forever, is allowed by the old one even when the new callee takes a
different number of steps.
:::
