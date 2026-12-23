import VersoManual
import Koan.Execution.CallbackGuard
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Guards on pairs of configurations of a run with callbacks" =>

:::moduleDocs (fingerprint := "9421448927588240924")
:::

:::readable Koan.CallInteraction.CCfg.Guard Koan.CallInteraction.CCfg.Matched (fingerprint := "34060860941832184")
A guard is a set of pairs of configurations of a run with callbacks, the source's first. A pair of frames is in it when the frames run the same ops of the same function from an environment and a traced state that the target's refines, and when the frame guard pairs them. A pair of waiting declarations is in it when they are the same suspended call of the same declaration, with an environment that the target's refines, at phases that the gate of the declaration relates. A pair of framed calls is in it when they are the same suspended call with the same slots, with an environment that the target's refines, at phases that the gate relates for the results that the slots leave to the world. No other pair of kinds is in it. The matched pairs are the guard under the universal frame relation: a pair of frames is matched when it runs the same ops from refining environments and states, and a pair of waiting declarations, or of framed calls, is matched at a gate.
:::

:::readable Koan.CallInteraction.CCfg.Guard.mono Koan.CallInteraction.CCfg.Guard.matched Koan.CallInteraction.CCfg.Guard.run_matched Koan.CallInteraction.CCfg.Guard.run_guarded Koan.CallInteraction.CCfg.Guard.wait_gate Koan.CallInteraction.CCfg.Guard.of_matched (fingerprint := "3587848087514785507")
A stronger gate and a stronger frame guard guard every pair that a weaker one guards. A guarded pair is matched, and every matched pair is guarded when the frame relation is universal. A pair of frames in the guard is matched and in the frame guard. A pair of waiting declarations in the guard is at the gate of its declaration, applied to the declaration's symbol, parameter types and result types.
:::

:::readable Koan.CallInteraction.CCfg.Guard.eq (fingerprint := "18352876337640288696")
In one module the pairs of equal configurations are guarded, under the equality relation and a gate that every phase has with itself, when values refine themselves: the source takes the target's own configuration.
:::

:::readable Koan.CallInteraction.CCfg.Guard.entry Koan.CallInteraction.CCfg.Guard.tailEntry (fingerprint := "1704583516533721614")
Under an unchanged function's entry guard, the source's entry and the target's, whose callee's environment and traced state refine the source's, start a guarded pair of frames. So under its tail entry guard do the two entries of a tail call in the caller's place.
:::

:::readable Koan.CallbackWorld.Conditions.guard_wait (fingerprint := "10770816135922013009")
At a guarded pair of waiting declarations, the gate of a comparison is a boundary guard: the two phases are related, the target's traced state refines the source's, and the two calls let the same handles escape, in the same order.
:::
