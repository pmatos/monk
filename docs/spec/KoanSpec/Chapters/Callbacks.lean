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

{includeReadable "." Koan.Execution.CallbackHooks "The hooks in a run with callbacks" KoanSpec.Execution.CallbackHooks (level := 1)}

{includeReadable "." Koan.Execution.CallbackHooksLift "Hooks lifted from memory in a run with callbacks" KoanSpec.Execution.CallbackHooksLift (level := 1)}

{includeReadable "." Koan.Execution.CallbackRunsWith "Callback runs over a chosen traced semantics" KoanSpec.Execution.CallbackRunsWith (level := 1)}

{includeReadable "." Koan.Execution.CallbackFinite "Fixed-answer finiteness through callbacks" KoanSpec.Execution.CallbackFinite (level := 1)}

{includeReadable "." Koan.Execution.CallbackRecording "Open callbacks during execution" KoanSpec.Execution.CallbackRecording (level := 1)}

{includeReadable "." Koan.Execution.CallbackObservation "Public prefixes of complete and diverging runs" KoanSpec.Execution.CallbackObservation (level := 1)}

{includeReadable "." Koan.Core.CallbackRules "Callback choices in the core dialect" KoanSpec.Core.CallbackRules (level := 1)}

{includeReadable "." Koan.Gpu.CallbackRules "Callback choices in combined core and GPU execution" KoanSpec.Gpu.CallbackRules (level := 1)}

{includeReadable "." Koan.Gpu.AsmCallbackRuns "Callback runs with assembly in core and GPU modules" KoanSpec.Gpu.AsmCallbackRuns (level := 1)}

{includeReadable "." Koan.Execution.CallbackBudget "Replaying a callback at a larger budget" KoanSpec.Execution.CallbackBudget (level := 1)}

{includeReadable "." Koan.Execution.CallbackExchanges "Matching completed declaration exchanges" KoanSpec.Execution.CallbackExchanges (level := 1)}

{includeReadable "." Koan.Execution.CallbackRequests "Requests admitted at a guarded boundary" KoanSpec.Execution.CallbackRequests (level := 1)}

{includeReadable "." Koan.Execution.CallbackDispatches "Following a direct or selected dispatch" KoanSpec.Execution.CallbackDispatches (level := 1)}

{includeReadable "." Koan.Execution.CallbackInstructions "Paths through an instruction" KoanSpec.Execution.CallbackInstructions (level := 1)}

{includeReadable "." Koan.Execution.CallbackControl "Matching one continuation" KoanSpec.Execution.CallbackControl (level := 1)}

{includeReadable "." Koan.Execution.CallBodyPaths "A call's body, one place at a time, whatever runs its ops" KoanSpec.Execution.CallBodyPaths (level := 1)}

{includeReadable "." Koan.Execution.CallBodySteps "The steps a call's body shows, whatever runs its ops" KoanSpec.Execution.CallBodySteps (level := 1)}

{includeReadable "." Koan.Execution.CallBodyAllowed "A call's body allows another, whatever runs its ops" KoanSpec.Execution.CallBodyAllowed (level := 1)}

{includeReadable "." Koan.Execution.ExternalCallRelation "Relating two interactive external calls" KoanSpec.Execution.ExternalCallRelation (level := 1)}

{includeReadable "." Koan.Execution.ExternalCallPaths "A marked external call, one place at a time" KoanSpec.Execution.ExternalCallPaths (level := 1)}

{includeReadable "." Koan.Execution.ExternalCallAllowed "A marked external call allows another" KoanSpec.Execution.ExternalCallAllowed (level := 1)}

{includeReadable "." Koan.Execution.CallbackTails "A tail call in the caller’s place" KoanSpec.Execution.CallbackTails (level := 1)}

{includeReadable "." Koan.Execution.CallbackSites "Selecting a call in the caller’s frame" KoanSpec.Execution.CallbackSites (level := 1)}

{includeReadable "." Koan.Execution.CallbackEntry "Entering a function with callbacks" KoanSpec.Execution.CallbackEntry (level := 1)}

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

{includeReadable "." Koan.Execution.CallbackFrameCall "A marked declaration's call, from inside its frame" KoanSpec.Execution.CallbackFrameCall (level := 1)}

{includeReadable "." Koan.Execution.CallbackFrameRuns "Runs of a marked call that waits inside its frame" KoanSpec.Execution.CallbackFrameRuns (level := 1)}

{includeReadable "." Koan.Execution.CallbackFrameSteps "The moves into and out of a marked call's frame are steps" KoanSpec.Execution.CallbackFrameSteps (level := 1)}

{includeReadable "." Koan.Execution.CallbackSlow "The fuel of a callback run that returns" KoanSpec.Execution.CallbackSlow (level := 1)}

{includeReadable "." Koan.Execution.CallbackCutExchange "Cutting a returning exchange with the world" KoanSpec.Execution.CallbackCutExchange (level := 1)}

{includeReadable "." Koan.Execution.CallbackCutRet "Cutting a callback run that returns" KoanSpec.Execution.CallbackCutRet (level := 1)}

{includeReadable "." Koan.Execution.CallbackListed "Finitely many calls of a callback run" KoanSpec.Execution.CallbackListed (level := 1)}

{includeReadable "." Koan.Execution.CallbackMoveFinite "Finitely many moves of a callback run" KoanSpec.Execution.CallbackMoveFinite (level := 1)}

{includeReadable "." Koan.Execution.CallbackMoveSel "A move of a callback run that infinitely many paths take" KoanSpec.Execution.CallbackMoveSel (level := 1)}

{includeReadable "." Koan.Execution.TraceGoodBranch "A branch of runs that shows its stream" KoanSpec.Execution.TraceGoodBranch (level := 1)}

{includeReadable "." Koan.Execution.CallbackBranch "The target's branch of moves, with callbacks" KoanSpec.Execution.CallbackBranch (level := 1)}

{includeReadable "." Koan.Execution.CallbackGuard "Guards on pairs of configurations of a run with callbacks" KoanSpec.Execution.CallbackGuard (level := 1)}

{includeReadable "." Koan.Execution.CallbackFollow "Following a frame's moves through callbacks" KoanSpec.Execution.CallbackFollow (level := 1)}

{includeReadable "." Koan.Execution.TraceBlocks "Moves of a branch in blocks" KoanSpec.Execution.TraceBlocks (level := 1)}

{includeReadable "." Koan.Execution.CallbackChain "Chains of moves of a callback run" KoanSpec.Execution.CallbackChain (level := 1)}

{includeReadable "." Koan.Execution.CallbackCallSteps "A configuration goes on by the runs of the function it calls" KoanSpec.Execution.CallbackCallSteps (level := 1)}

{includeReadable "." Koan.Execution.CallbackNextMoves "A step to the next program point is a chain of moves" KoanSpec.Execution.CallbackNextMoves (level := 1)}

{includeReadable "." Koan.Execution.CallbackAnswers "The world's answers to a call that it finishes" KoanSpec.Execution.CallbackAnswers (level := 1)}

{includeReadable "." Koan.Execution.CallbackFollowCall "The source follows a whole call that returns" KoanSpec.Execution.CallbackFollowCall (level := 1)}

{includeReadable "." Koan.Execution.CallbackFollowWorld "The source follows a request and a callback's return" KoanSpec.Execution.CallbackFollowWorld (level := 1)}

{includeReadable "." Koan.Execution.CallbackFollowBox "A changed function that the target enters and never leaves" KoanSpec.Execution.CallbackFollowBox (level := 1)}

{includeReadable "." Koan.Execution.CallbackFollowEnter "The source follows an entry that never returns" KoanSpec.Execution.CallbackFollowEnter (level := 1)}

{includeReadable "." Koan.Execution.CallbackFollowSetting "What following a run with callbacks assumes" KoanSpec.Execution.CallbackFollowSetting (level := 1)}

{includeReadable "." Koan.Execution.CallbackFollowFrame "The source follows the target's frame by a block of moves" KoanSpec.Execution.CallbackFollowFrame (level := 1)}

{includeReadable "." Koan.Execution.CallbackFollowStep "The source's step at a guarded pair of frames" KoanSpec.Execution.CallbackFollowStep (level := 1)}

{includeReadable "." Koan.Execution.CallbackFollowWait "The source's step at a guarded waiting pair" KoanSpec.Execution.CallbackFollowWait (level := 1)}

{includeReadable "." Koan.Execution.CallbackFollowFramed "The source's step at a guarded pair of framed calls" KoanSpec.Execution.CallbackFollowFramed (level := 1)}

{includeReadable "." Koan.Execution.CallbackFollowAllows "The source allows every stream that the target shows" KoanSpec.Execution.CallbackFollowAllows (level := 1)}

{includeReadable "." Koan.Execution.CallbackDiverges "Divergence through callbacks refines" KoanSpec.Execution.CallbackDiverges (level := 1)}

{includeReadable "." Koan.Execution.CallbackDivergesSelf "A module compared with itself through a divergence" KoanSpec.Execution.CallbackDivergesSelf (level := 1)}

{includeReadable "." Koan.Execution.CallbackReplaceBody "Replacing a body refines every outcome through callbacks" KoanSpec.Execution.CallbackReplaceBody (level := 1)}

{includeReadable "." Koan.Core.CallbackRefines "Replacing a core body refines every outcome through callbacks" KoanSpec.Core.CallbackRefines (level := 1)}

{includeReadable "." Koan.Gpu.CallbackRefines "Replacing a core and GPU body refines every outcome through callbacks" KoanSpec.Gpu.CallbackRefines (level := 1)}
