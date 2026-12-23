import VersoManual
import Koan.Execution.CallbackCallSteps
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on a configuration goes on by the runs of the function it calls, which renders
`Koan.Execution.CallbackCallSteps` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "A configuration goes on by the runs of the function it calls: readable blocks" =>

:::moduleDocs (fingerprint := "4595222218835326378")
:::

:::readable Koan.CallInteraction.halfRun Koan.CallInteraction.enterExh Koan.CallInteraction.CCfg.tStep_halfRun Koan.CallInteraction.tShows_halfRun (fingerprint := "6782704193890057589")
*A step to a dispatch.* The paths of a function's dispatch that run out of
fuel, at each budget, are its marked traces. A run of half steps takes
those of a run at half the number. A configuration goes on by a step over
half steps to such a run when, at each budget, it has shown part of the
step's trace, or goes on, after the trace, by every path of the run at a
budget whose fuel it covers. A run that shows a stream shows it over half
steps too, with twice the deadlines.
:::

:::readable Koan.CallInteraction.CCfg.Calls.tStep Koan.CallInteraction.CCfg.Calls.ub Koan.CallInteraction.CCfg.Calls.allows (fingerprint := "7841661974877421757")
*Theorems: a configuration that calls goes on by the dispatch.* A
configuration that calls a function, by an op or by a callback that the
world asks for, goes on by the function's dispatch, after the call's acts,
when every op and response shows exactly its step. UB of the dispatch is
UB of the configuration after the call's acts. So when the dispatch hits UB
after acts that a stream first shows, refined, or shows at every budget a
stream that the stream refines, the configuration allows the stream after
acts that refine the call's.
:::

:::readable Koan.CallInteraction.enterExh_of_entered Koan.CallInteraction.enterExh_good (fingerprint := "14275436028079797838")
*Theorems: a dispatch through one of its entries.* A dispatch shows every
stream that its function's ops show at every budget after one of its
entries that shows nothing. A dispatch that shows a stream at unboundedly
many budgets shows it so from its function's ops after one of its entries,
when what a call does at the places of a signature shows nothing and has
finitely many outcomes: one entry is taken at unboundedly many of them.
:::
