import VersoManual
import Koan
import KoanSpecSite.ReadableElab
import KoanSpec.ReadableDocs

open Verso.Genre Manual
open KoanSpecSite

set_option pp.rawOnError true

/-!
The chapter on callback runs of the koan specification, which
`KoanSpec.lean` includes after the chapter on traces. It is a document of
its own so that the chapter on traces keeps within the file-size budget
(ADR-2026-10-28-0724), and it holds the sections on the budget of a
callback run, the exchanges and paths through it, and its cuts and pace.
Each section renders one module of `lean/Koan`.
-/

#doc (Manual) "Callback runs" =>

A callback run is a program that, at a declaration, suspends and asks the
world to make a call of its own; the world's answer resumes it. The
sections below follow it in the traced layer: the budget it replays at, the
exchanges and continuations it may take, and the cuts and pace of its
returns.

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
