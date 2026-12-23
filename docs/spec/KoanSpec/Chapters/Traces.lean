import VersoManual
import Koan
import KoanSpecSite.ReadableElab
import KoanSpec.ReadableDocs

open Verso.Genre Manual
open KoanSpecSite

set_option pp.rawOnError true

/-!
The chapter on traces of the koan specification, which `KoanSpec.lean`
includes after the chapter on memory. It is a document of its own so that
the chapter on memory keeps within the file-size budget
(ADR-2026-10-28-0724). Each section renders one module of `lean/Koan`.
-/

#doc (Manual) "Traces" =>

The events that a run shows to the world outside it, the layer in which a
run shows them, and refinement of the traced runs of functions for every
world (ADR-2026-11-09-1540), what the world sees, the core's events, what
an external call lets escape and the core's rule for one, and the core's
traced runs, on which refined arguments and congruence in the callee hold.

{includeReadable "." Koan.Execution.Trace "Traces of events" KoanSpec.Execution.Trace (level := 1)}

{includeReadable "." Koan.Execution.TraceMonad "The traced layer" KoanSpec.Execution.TraceMonad (level := 1)}

{includeReadable "." Koan.Execution.TraceRuns "Traced runs" KoanSpec.Execution.TraceRuns (level := 1)}

{includeReadable "." Koan.Execution.TraceWorld "The world and escaped memory" KoanSpec.Execution.TraceWorld (level := 1)}

{includeReadable "." Koan.Execution.TraceScript "Scripted worlds" KoanSpec.Execution.TraceScript (level := 1)}

{includeReadable "." Koan.Execution.Observe "Pointers under a renaming" KoanSpec.Execution.Observe (level := 1)}

{includeReadable "." Koan.Core.Observe "The pointers of the core's values" KoanSpec.Core.Observe (level := 1)}

{includeReadable "." Koan.Execution.ObserveEnd "The end of a return" KoanSpec.Execution.ObserveEnd (level := 1)}

{includeReadable "." Koan.Execution.ObserveEndLaws "Laws of the end of a return" KoanSpec.Execution.ObserveEndLaws (level := 1)}

{includeReadable "." Koan.Execution.TraceDialect "A dialect's traced runs" KoanSpec.Execution.TraceDialect (level := 1)}

{includeReadable "." Koan.Execution.TraceHooks "The default hooks in the traced layer" KoanSpec.Execution.TraceHooks (level := 1)}

{includeReadable "." Koan.Execution.TraceLift "Traced runs of a dialect with no event" KoanSpec.Execution.TraceLift (level := 1)}

{includeReadable "." Koan.Execution.TraceRefine "Refinement over the traced runs of a dialect with no event" KoanSpec.Execution.TraceRefine (level := 1)}

{includeReadable "." Koan.Execution.TraceObligations "Monotonicity in the traced layer" KoanSpec.Execution.TraceObligations (level := 1)}

{includeReadable "." Koan.Execution.TraceObligationLaws "Ops monotone in the traced layer" KoanSpec.Execution.TraceObligationLaws (level := 1)}

{includeReadable "." Koan.Execution.TraceHooksSilent "Places of a call that show nothing" KoanSpec.Execution.TraceHooksSilent (level := 1)}

{includeReadable "." Koan.Execution.TraceHooksMonotone "Places of a call, monotone in the traced layer" KoanSpec.Execution.TraceHooksMonotone (level := 1)}

{includeReadable "." Koan.Execution.TracePaths "Paths of the interpreter in the traced layer" KoanSpec.Execution.TracePaths (level := 1)}

{includeReadable "." Koan.Execution.TraceTailsAt "A traced tail call and its callee" KoanSpec.Execution.TraceTailsAt (level := 1)}

{includeReadable "." Koan.Execution.TraceStepWays "The ways a traced step goes on" KoanSpec.Execution.TraceStepWays (level := 1)}

{includeReadable "." Koan.Execution.TraceCallPath "A traced call, one place at a time" KoanSpec.Execution.TraceCallPath (level := 1)}

{includeReadable "." Koan.Execution.TraceStepPaths "A traced run of ops, one step at a time" KoanSpec.Execution.TraceStepPaths (level := 1)}

{includeReadable "." Koan.Execution.TraceCallSource "A traced call of the target, followed back" KoanSpec.Execution.TraceCallSource (level := 1)}

{includeReadable "." Koan.Execution.TraceOpsRefine "A traced run of ops on refined environments and states" KoanSpec.Execution.TraceOpsRefine (level := 1)}

{includeReadable "." Koan.Execution.TraceArgs "Refined arguments over traced runs: returns, UB and each budget" KoanSpec.Execution.TraceArgs (level := 1)}

{includeReadable "." Koan.Execution.TraceSteps "The first steps of a marked trace" KoanSpec.Execution.TraceSteps (level := 1)}

{includeReadable "." Koan.Execution.TraceFinite "Ops of finitely many outcomes, given the world's answers" KoanSpec.Execution.TraceFinite (level := 1)}

{includeReadable "." Koan.Execution.TraceHookSteps "The places of a call show no step" KoanSpec.Execution.TraceHookSteps (level := 1)}

{includeReadable "." Koan.Execution.TraceHooksDialect "A dialect's hooks in the traced layer" KoanSpec.Execution.TraceHooksDialect (level := 1)}

{includeReadable "." Koan.Execution.TraceKonig "Divergence of a traced run, by König's lemma" KoanSpec.Execution.TraceKonig (level := 1)}

{includeReadable "." Koan.Execution.TraceChain "Calls between two steps" KoanSpec.Execution.TraceChain (level := 1)}

{includeReadable "." Koan.Execution.TracePace "The fuel of a return" KoanSpec.Execution.TracePace (level := 1)}

{includeReadable "." Koan.Execution.TraceCut "Truncated paths and cuts" KoanSpec.Execution.TraceCut (level := 1)}

{includeReadable "." Koan.Execution.TraceCutCall "Cutting a traced call through its hooks" KoanSpec.Execution.TraceCutCall (level := 1)}

{includeReadable "." Koan.Execution.TraceTruncateTail "Truncating a traced tail call" KoanSpec.Execution.TraceTruncateTail (level := 1)}

{includeReadable "." Koan.Execution.TraceTruncate "Truncating a traced run" KoanSpec.Execution.TraceTruncate (level := 1)}

{includeReadable "." Koan.Execution.TraceFiniteRuns "Finitely many traces at one budget" KoanSpec.Execution.TraceFiniteRuns (level := 1)}

{includeReadable "." Koan.Execution.TraceEnters "A traced call enters its callee" KoanSpec.Execution.TraceEnters (level := 1)}

{includeReadable "." Koan.Execution.TraceEntersFinite "Finitely many entries of a call" KoanSpec.Execution.TraceEntersFinite (level := 1)}

{includeReadable "." Koan.Execution.TraceDiverge "Refined arguments over traced runs, divergence included" KoanSpec.Execution.TraceDiverge (level := 1)}

{includeReadable "." Koan.Execution.TraceAhead "More fuel, in the traced layer" KoanSpec.Execution.TraceAhead (level := 1)}

{includeReadable "." Koan.Execution.TraceBlackBox "Two modules in the traced layer, compared call by call" KoanSpec.Execution.TraceBlackBox (level := 1)}

{includeReadable "." Koan.Execution.TraceBranch "Streams of acts and branches of moves" KoanSpec.Execution.TraceBranch (level := 1)}

{includeReadable "." Koan.Execution.TraceCallPace "A callee's return, paced" KoanSpec.Execution.TraceCallPace (level := 1)}

{includeReadable "." Koan.Execution.TraceMoves "Configurations and their moves" KoanSpec.Execution.TraceMoves (level := 1)}

{includeReadable "." Koan.Execution.TraceEntersAllowed "An entry allowed by an entry" KoanSpec.Execution.TraceEntersAllowed (level := 1)}

{includeReadable "." Koan.Execution.TraceExitAllowed "Allowed once the innermost frame is left" KoanSpec.Execution.TraceExitAllowed (level := 1)}

{includeReadable "." Koan.Execution.TraceHooksLaws "What the traced refinement theorems ask of a dialect's hooks" KoanSpec.Execution.TraceHooksLaws (level := 1)}

{includeReadable "." Koan.Execution.TraceHooksLift "Hooks lifted from memory to the traced layer" KoanSpec.Execution.TraceHooksLift (level := 1)}

{includeReadable "." Koan.Execution.TraceEntersOnce "Calls that enter their callees in one way" KoanSpec.Execution.TraceEntersOnce (level := 1)}

{includeReadable "." Koan.Execution.TraceGuard "Guards: the source path that a proof of refinement picks" KoanSpec.Execution.TraceGuard (level := 1)}

{includeReadable "." Koan.Execution.TraceGuardInstances "Guards that hold of every run" KoanSpec.Execution.TraceGuardInstances (level := 1)}

{includeReadable "." Koan.Execution.TraceGuardCall "Selecting the source call at callee entry" KoanSpec.Execution.TraceGuardCall (level := 1)}

{includeReadable "." Koan.Execution.TraceTailAllowed "A traced tail call, allowed" KoanSpec.Execution.TraceTailAllowed (level := 1)}

{includeReadable "." Koan.Execution.TraceCallsAllowed "Every return and UB of the target, allowed, call by call" KoanSpec.Execution.TraceCallsAllowed (level := 1)}

{includeReadable "." Koan.Execution.TraceRunsFrom "Traced runs from a given traced state" KoanSpec.Execution.TraceRunsFrom (level := 1)}

{includeReadable "." Koan.Execution.TraceArgsFrom "Refined arguments over traced runs from a given traced state" KoanSpec.Execution.TraceArgsFrom (level := 1)}

{includeReadable "." Koan.Execution.TraceReplace "Congruence in the callee over traced runs: returns and UB" KoanSpec.Execution.TraceReplace (level := 1)}

{includeReadable "." Koan.Execution.TraceMoveCases "How a run goes on by moves" KoanSpec.Execution.TraceMoveCases (level := 1)}

{includeReadable "." Koan.Execution.TraceCallsFinite "Finitely many calls, and tail calls" KoanSpec.Execution.TraceCallsFinite (level := 1)}

{includeReadable "." Koan.Execution.TraceMoveFinite "Finitely many moves" KoanSpec.Execution.TraceMoveFinite (level := 1)}

{includeReadable "." Koan.Execution.TraceGood "A stream at unboundedly many budgets" KoanSpec.Execution.TraceGood (level := 1)}

{includeReadable "." Koan.Execution.TraceMoveSel "The pigeonhole step" KoanSpec.Execution.TraceMoveSel (level := 1)}

{includeReadable "." Koan.Execution.TraceTargetBranch "The target's branch" KoanSpec.Execution.TraceTargetBranch (level := 1)}

{includeReadable "." Koan.Execution.TraceShowsObs "Streams and outcomes that diverge" KoanSpec.Execution.TraceShowsObs (level := 1)}

{includeReadable "." Koan.Execution.TraceFollow "The source follows the target" KoanSpec.Execution.TraceFollow (level := 1)}

{includeReadable "." Koan.Execution.TraceEntryGood "A diverging run through one of its entries" KoanSpec.Execution.TraceEntryGood (level := 1)}

{includeReadable "." Koan.Execution.TraceFollowBox "A black box whose callee diverges in the target" KoanSpec.Execution.TraceFollowBox (level := 1)}

{includeReadable "." Koan.Execution.TraceFollowStep "One move of the source" KoanSpec.Execution.TraceFollowStep (level := 1)}

{includeReadable "." Koan.Execution.TraceCalleeDiverge "Divergence across black boxes" KoanSpec.Execution.TraceCalleeDiverge (level := 1)}

{includeReadable "." Koan.Execution.TraceReplaceDiverge "Congruence in the callee over traced runs, divergence included" KoanSpec.Execution.TraceReplaceDiverge (level := 1)}

{includeReadable "." Koan.Execution.TraceLiftFrom "Traced runs from a traced state, for a dialect that lifts its semantics with memory" KoanSpec.Execution.TraceLiftFrom (level := 1)}

{includeReadable "." Koan.Execution.TraceSeen "What the world sees" KoanSpec.Execution.TraceSeen (level := 1)}

{includeReadable "." Koan.Core.Event "The core's events" KoanSpec.Core.Event (level := 1)}
{includeReadable "." Koan.Core.AsmBlock "The assembly block and its effect declaration" KoanSpec.Core.AsmBlock (level := 1)}

{includeReadable "." Koan.Core.AsmRequest "What observable assembly shows" KoanSpec.Core.AsmRequest (level := 1)}

{includeReadable "." Koan.Core.AsmReply "Pointers in a keyed assembly answer" KoanSpec.Core.AsmReply (level := 1)}

{includeReadable "." Koan.Core.AsmWorld "Assembly with a world" KoanSpec.Core.AsmWorld (level := 1)}

{includeReadable "." Koan.Core.AsmNoWorld "Assembly without a supplied world" KoanSpec.Core.AsmNoWorld (level := 1)}

{includeReadable "." Koan.Execution.TraceEscape "What an external call lets escape" KoanSpec.Execution.TraceEscape (level := 1)}

{includeReadable "." Koan.Execution.TraceEscapeLaws "What an external call lets escape is the closure" KoanSpec.Execution.TraceEscapeLaws (level := 1)}

{includeReadable "." Koan.Execution.TraceWorldRefine "What the world gives, on refined traced states" KoanSpec.Execution.TraceWorldRefine (level := 1)}

{includeReadable "." Koan.Core.ExtCallRule "The core's traced external-call rule" KoanSpec.Core.ExtCallRule (level := 1)}

{includeReadable "." Koan.Core.VolatileRule "Volatile memory access" KoanSpec.Core.VolatileRule (level := 1)}

{includeReadable "." Koan.Core.VolatileLaws "Refinement of volatile accesses" KoanSpec.Core.VolatileLaws (level := 1)}

{includeReadable "." Koan.Gpu.TraceExtCall "External calls of the core and GPU" KoanSpec.Gpu.TraceExtCall (level := 1)}

{includeReadable "." Koan.Core.Trace "The core's traced runs" KoanSpec.Core.Trace (level := 1)}

{includeReadable "." Koan.Core.CallCopyOnce "The copies of a call's aggregates have one outcome" KoanSpec.Core.CallCopyOnce (level := 1)}

{includeReadable "." Koan.Execution.TraceMemPaths "Memory paths before the first world interaction" KoanSpec.Execution.TraceMemPaths (level := 1)}

{includeReadable "." Koan.Execution.MemoryEndModes "Modes that see the end of a return" KoanSpec.Execution.MemoryEndModes (level := 1)}

{includeReadable "." Koan.Core.AsmPrimitive "Typed assembly execution" KoanSpec.Core.AsmPrimitive (level := 1)}

{includeReadable "." Koan.Core.AsmValueLaws "Assembly faults and poison results" KoanSpec.Core.AsmValueLaws (level := 1)}

{includeReadable "." Koan.Core.AsmMemoryLaws "Memory changes permitted by assembly" KoanSpec.Core.AsmMemoryLaws (level := 1)}

{includeReadable "." Koan.Core.AsmReadView "Assembly observations of unread memory" KoanSpec.Core.AsmReadView (level := 1)}

{includeReadable "." Koan.Core.AsmReadActions "Replaying assembly memory actions" KoanSpec.Core.AsmReadActions (level := 1)}

{includeReadable "." Koan.Core.AsmReadLaws "The read-set obligation for assembly" KoanSpec.Core.AsmReadLaws (level := 1)}

{includeReadable "." Koan.Core.AsmProgress "Returning assembly executions" KoanSpec.Core.AsmProgress (level := 1)}

{includeReadable "." Koan.Core.AsmScript "Ordered and keyed assembly responses" KoanSpec.Core.AsmScript (level := 1)}

{includeReadable "." Koan.Core.AsmConsume "Consuming an assembly response" KoanSpec.Core.AsmConsume (level := 1)}

{includeReadable "." Koan.Core.AsmScriptResults "Typed results of scripted assembly" KoanSpec.Core.AsmScriptResults (level := 1)}

{includeReadable "." Koan.Core.AsmFinite "Finite branching after choosing an assembly world" KoanSpec.Core.AsmFinite (level := 1)}

{includeReadable "." Koan.Core.AsmAccess "Assembly access agreement" KoanSpec.Core.AsmAccess (level := 1)}

{includeReadable "." Koan.Core.AsmAccessRuns "Fixed and possible worlds at matching accesses" KoanSpec.Core.AsmAccessRuns (level := 1)}

{includeReadable "." Koan.Core.AsmRenaming "Renaming assembly requests and answers" KoanSpec.Core.AsmRenaming (level := 1)}

{includeReadable "." Koan.Core.AsmHandleRenaming "Allocation identities behind assembly handles" KoanSpec.Core.AsmHandleRenaming (level := 1)}

{includeReadable "." Koan.Core.AsmReadRenaming "Reading corresponding assembly replies" KoanSpec.Core.AsmReadRenaming (level := 1)}

{includeReadable "." Koan.Core.AsmCapabilities "Matching writable and allocatable assembly views" KoanSpec.Core.AsmCapabilities (level := 1)}

{includeReadable "." Koan.Core.AsmFinishRenaming "Return values and persistent escapes after assembly" KoanSpec.Core.AsmFinishRenaming (level := 1)}

{includeReadable "." Koan.Core.AsmAnswerRenaming "Replaying ordered and keyed assembly responses" KoanSpec.Core.AsmAnswerRenaming (level := 1)}

{includeReadable "." Koan.Core.AsmMatchRuns "Assembly refinement under an allocation renaming" KoanSpec.Core.AsmMatchRuns (level := 1)}

{includeReadable "." Koan.Execution.ScriptTree "State and paths of a scripted world" KoanSpec.Execution.ScriptTree (level := 1)}

{includeReadable "." Koan.Execution.ScriptTreeRuns "Scripted function paths" KoanSpec.Execution.ScriptTreeRuns (level := 1)}

{includeReadable "." Koan.Core.ScriptCall "Answering a declared call" KoanSpec.Core.ScriptCall (level := 1)}

{includeReadable "." Koan.Gpu.ScriptedRuns "Running a script on the core and GPU" KoanSpec.Gpu.ScriptedRuns (level := 1)}

{includeReadable "." Koan.Gpu.ScriptedSound "Scripted paths in the observed semantics" KoanSpec.Gpu.ScriptedSound (level := 1)}

{includeReadable "." Koan.Core.VolatileDispatch "Selecting a volatile access" KoanSpec.Core.VolatileDispatch (level := 1)}

{includeReadable "." Koan.Sum.TraceOperation "Injecting an operation into a traced sum" KoanSpec.Sum.TraceOperation (level := 1)}

{includeReadable "." Koan.Sum.HookLaws "What a sum's calls do at the places of a signature" KoanSpec.Sum.HookLaws (level := 1)}

{includeReadable "." Koan.Gpu.ScriptedVolatile "Answering a volatile operation in a script" KoanSpec.Gpu.ScriptedVolatile (level := 1)}

{includeReadable "." Koan.Core.AsmRuns "A world shared across core calls" KoanSpec.Core.AsmRuns (level := 1)}

{includeReadable "." Koan.Gpu.Asm "Assembly sites in a mixed module" KoanSpec.Gpu.Asm (level := 1)}

{includeReadable "." Koan.Gpu.AsmRuns "Possible assembly worlds in a mixed module" KoanSpec.Gpu.AsmRuns (level := 1)}

{includeReadable "." Koan.Gpu.ScriptedAsm "Resuming mixed-dialect assembly" KoanSpec.Gpu.ScriptedAsm (level := 1)}

{includeReadable "." Koan.Gpu.ScriptedAsmWorld "Assembly in a scripted core and GPU run" KoanSpec.Gpu.ScriptedAsmWorld (level := 1)}

{includeReadable "." Koan.Gpu.ScriptedAsmSound "Scripted assembly paths in the observed semantics" KoanSpec.Gpu.ScriptedAsmSound (level := 1)}

{includeReadable "." Koan.Execution.ReachMorphism "Transporting execution along reachable functions" KoanSpec.Execution.ReachMorphism (level := 1)}

{includeReadable "." Koan.Execution.ReachOp "Which instructions an entry can execute" KoanSpec.Execution.ReachOp (level := 1)}

{includeReadable "." Koan.Core.AsmQuietRuns "Assembly-free core entries" KoanSpec.Core.AsmQuietRuns (level := 1)}

{includeReadable "." Koan.Core.AsmOrdinaryRefine "Argument refinement for assembly-free core code" KoanSpec.Core.AsmOrdinaryRefine (level := 1)}

{includeReadable "." Koan.Core.AsmOrdinaryFinite "Finite ordinary memory runs" KoanSpec.Core.AsmOrdinaryFinite (level := 1)}

{includeReadable "." Koan.Gpu.AsmQuietRuns "Assembly-free entries at a GPU work-item" KoanSpec.Gpu.AsmQuietRuns (level := 1)}
