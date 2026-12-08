import VersoManual
import Koan
import KoanSpecSite.ReadableElab
import KoanSpec.ReadableDocs

open Verso.Genre Manual
open KoanSpecSite

set_option pp.rawOnError true

/-!
The chapter on callbacks of the koan specification, which `KoanSpec.lean`
includes after the chapter on traces. It is a document of its own so that
the chapter on traces keeps within the file-size budget
(ADR-2026-10-28-0724). Each section renders one module of `lean/Koan`.
-/

#doc (Manual) "Callbacks" =>

Runs in which the world, while it answers an external call, calls back
functions of the module: the world's responses, whole runs and their traces,
refinement of completed runs when a function's body is replaced, and the
configurations and moves by which a run that diverges is followed.

{includeReadable "." Koan.Execution.Callback "Suspending a declaration for a callback" KoanSpec.Execution.Callback (level := 1)}

{includeReadable "." Koan.Execution.CallbackWorld "Typed callback requests and grants" KoanSpec.Execution.CallbackWorld (level := 1)}

{includeReadable "." Koan.Execution.CallbackTrace "Observing nested callbacks" KoanSpec.Execution.CallbackTrace (level := 1)}

{includeReadable "." Koan.Execution.CallbackScript "Reading the world at a callback boundary" KoanSpec.Execution.CallbackScript (level := 1)}

{includeReadable "." Koan.Execution.CallbackNesting "Nesting of callback trace prefixes" KoanSpec.Execution.CallbackNesting (level := 1)}

{includeReadable "." Koan.Execution.CallbackSound "Scripted paths through callback bodies" KoanSpec.Execution.CallbackSound (level := 1)}

{includeReadable "." Koan.Gpu.CallbackRun "Callback execution on the core and GPU" KoanSpec.Gpu.CallbackRun (level := 1)}

{includeReadable "." Koan.Execution.CallbackRefine "World choices at refining callback boundaries" KoanSpec.Execution.CallbackRefine (level := 1)}

{includeReadable "." Koan.Execution.CallbackRuns "Whole-program runs with callbacks" KoanSpec.Execution.CallbackRuns (level := 1)}

{includeReadable "." Koan.Execution.CallbackFinite "Fixed-answer finiteness through callbacks" KoanSpec.Execution.CallbackFinite (level := 1)}

{includeReadable "." Koan.Execution.CallbackRecording "Open callbacks during execution" KoanSpec.Execution.CallbackRecording (level := 1)}

{includeReadable "." Koan.Execution.CallbackObservation "Public prefixes of complete and diverging runs" KoanSpec.Execution.CallbackObservation (level := 1)}

{includeReadable "." Koan.Core.CallbackRules "Callback choices in the core dialect" KoanSpec.Core.CallbackRules (level := 1)}

{includeReadable "." Koan.Gpu.CallbackRules "Callback choices in combined core and GPU execution" KoanSpec.Gpu.CallbackRules (level := 1)}

{includeReadable "." Koan.Execution.CallbackBudget "Replaying a callback at a larger budget" KoanSpec.Execution.CallbackBudget (level := 1)}

{includeReadable "." Koan.Execution.CallbackExchanges "Matching completed declaration exchanges" KoanSpec.Execution.CallbackExchanges (level := 1)}

{includeReadable "." Koan.Execution.CallbackRequests "Requests admitted at a guarded boundary" KoanSpec.Execution.CallbackRequests (level := 1)}

{includeReadable "." Koan.Execution.CallbackDispatches "Following a direct or selected dispatch" KoanSpec.Execution.CallbackDispatches (level := 1)}

{includeReadable "." Koan.Execution.CallbackInstructions "Paths through an instruction" KoanSpec.Execution.CallbackInstructions (level := 1)}

{includeReadable "." Koan.Execution.CallbackControl "Matching one continuation" KoanSpec.Execution.CallbackControl (level := 1)}

{includeReadable "." Koan.Execution.CallbackTails "A tail call in the caller’s place" KoanSpec.Execution.CallbackTails (level := 1)}

{includeReadable "." Koan.Execution.CallbackSites "Selecting a call in the caller’s frame" KoanSpec.Execution.CallbackSites (level := 1)}

{includeReadable "." Koan.Execution.CallbackContracts "Contracts at program and callback entries" KoanSpec.Execution.CallbackContracts (level := 1)}

{includeReadable "." Koan.Execution.CallbackCompleted "Completed paths across replacement" KoanSpec.Execution.CallbackCompleted (level := 1)}

{includeReadable "." Koan.Execution.CallbackObservedEnds "Observing completed callback runs" KoanSpec.Execution.CallbackObservedEnds (level := 1)}

{includeReadable "." Koan.Execution.CallbackSelf "A module compared with itself across callbacks" KoanSpec.Execution.CallbackSelf (level := 1)}

{includeReadable "." Koan.Execution.CallbackCfg "Configurations and moves of a run with callbacks" KoanSpec.Execution.CallbackCfg (level := 1)}

{includeReadable "." Koan.Execution.CallbackMoves "Moves of a run with callbacks go on and hit UB" KoanSpec.Execution.CallbackMoves (level := 1)}

{includeReadable "." Koan.Execution.CallbackCut "Cutting a callback run to a smaller budget" KoanSpec.Execution.CallbackCut (level := 1)}

{includeReadable "." Koan.Execution.CallbackPace "The pace of a callback run" KoanSpec.Execution.CallbackPace (level := 1)}

{includeReadable "." Koan.Execution.CallbackHalf "Half steps of a callback run" KoanSpec.Execution.CallbackHalf (level := 1)}

{includeReadable "." Koan.Execution.CallbackFirst "The first move of a callback run's path" KoanSpec.Execution.CallbackFirst (level := 1)}

{includeReadable "." Koan.Execution.CallbackSilent "Moves of a callback run that show no step" KoanSpec.Execution.CallbackSilent (level := 1)}

{includeReadable "." Koan.Execution.CallbackSteps "The moves of a callback run are steps" KoanSpec.Execution.CallbackSteps (level := 1)}

{includeReadable "." Koan.Execution.CallbackSlow "The fuel of a callback run that returns" KoanSpec.Execution.CallbackSlow (level := 1)}

{includeReadable "." Koan.Execution.CallbackCutExchange "Cutting a returning exchange with the world" KoanSpec.Execution.CallbackCutExchange (level := 1)}

{includeReadable "." Koan.Execution.CallbackCutRet "Cutting a callback run that returns" KoanSpec.Execution.CallbackCutRet (level := 1)}

{includeReadable "." Koan.Execution.CallbackMoveFinite "Finitely many moves of a callback run" KoanSpec.Execution.CallbackMoveFinite (level := 1)}

{includeReadable "." Koan.Execution.CallbackMoveSel "A move of a callback run that infinitely many paths take" KoanSpec.Execution.CallbackMoveSel (level := 1)}

{includeReadable "." Koan.Execution.TraceGoodBranch "A branch of runs that shows its stream" KoanSpec.Execution.TraceGoodBranch (level := 1)}

{includeReadable "." Koan.Execution.CallbackBranch "The target's branch of moves, with callbacks" KoanSpec.Execution.CallbackBranch (level := 1)}

{includeReadable "." Koan.Execution.CallbackGuard "Guards on pairs of configurations of a run with callbacks" KoanSpec.Execution.CallbackGuard (level := 1)}

{includeReadable "." Koan.Execution.CallbackFollow "Following a frame's moves through callbacks" KoanSpec.Execution.CallbackFollow (level := 1)}

{includeReadable "." Koan.Execution.CallbackFollowBranch "The branch of a callback run, with its call origins" KoanSpec.Execution.CallbackFollowBranch (level := 1)}

{includeReadable "." Koan.Execution.CallbackBranchStep "The branch's first move: requesting a declaration" KoanSpec.Execution.CallbackBranchStep (level := 1)}

{includeReadable "." Koan.Execution.CallbackBranchAnswer "The branch's second move: answering with a callback" KoanSpec.Execution.CallbackBranchAnswer (level := 1)}

{includeReadable "." Koan.Execution.CallbackPath "Partial exchange paths to a later phase" KoanSpec.Execution.CallbackPath (level := 1)}

{includeReadable "." Koan.Execution.CallbackBranchFinish "Finishing a call at any phase of its exchange" KoanSpec.Execution.CallbackBranchFinish (level := 1)}

{includeReadable "." Koan.Execution.CallbackCompletedFinite "Finitely many completed steps of a waiting declaration" KoanSpec.Execution.CallbackCompletedFinite (level := 1)}

{includeReadable "." Koan.Execution.CallbackBranchAttach "Attaching a call's answer to its exchange path" KoanSpec.Execution.CallbackBranchAttach (level := 1)}
