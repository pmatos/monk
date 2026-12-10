import KoanSpec.Execution.CallbackMoveFinite
import KoanSpec.Execution.CallbackMoveSel
import KoanSpec.Execution.TraceGoodBranch
import KoanSpec.Execution.CallbackBranch
import KoanSpec.Execution.CallbackGuard
import KoanSpec.Execution.CallbackFollow
import KoanSpec.Execution.TraceBlocks
import KoanSpec.Execution.CallbackChain
import KoanSpec.Execution.CallbackNextMoves
import KoanSpec.Execution.CallbackAnswers
import KoanSpec.Execution.CallbackFollowCall
import KoanSpec.Execution.CallbackFollowWorld
import KoanSpec.Execution.CallbackFollowBox
import KoanSpec.Execution.CallbackFollowEnter
import KoanSpec.Execution.CallbackFollowSetting
import KoanSpec.Execution.CallbackFollowFrame
import KoanSpec.Execution.CallbackFollowStep
import KoanSpec.Execution.CallbackFollowWait
import KoanSpec.Execution.CallbackFollowAllows

/-!
The readable documents of the proof that a source follows a target's run
with callbacks, divergence included. `KoanSpec.ReadableDocs` imports them
from here, which keeps it within the file-size budget (ADR-2026-10-28-0724).
-/
