import VersoManual
import Koan.Execution.CallbackGuard
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Guards on pairs of configurations of a run with callbacks" =>

:::moduleDocs (fingerprint := "7957235423615424653")
:::

:::readable Koan.CallInteraction.CCfg.Guard Koan.CallInteraction.CCfg.Matched (fingerprint := "4541310965679189861")
A guard is a set of pairs of configurations of a run with callbacks, the source's first. A pair of frames is in it when the frames run the same ops of the same function from an environment and a traced state that the target's refines, and when the frame guard pairs them. A pair of waiting declarations is in it when they are the same suspended call of the same declaration, with an environment that the target's refines, at phases that the gate of the declaration relates. No pair of a frame and a waiting declaration is in it. The matched pairs are the guard under the universal frame relation: a pair of frames is matched when it runs the same ops from refining environments and states, and a pair of waiting declarations is matched at a gate.
:::

:::readable Koan.CallInteraction.CCfg.Guard.mono Koan.CallInteraction.CCfg.Guard.matched Koan.CallInteraction.CCfg.Guard.run_matched Koan.CallInteraction.CCfg.Guard.run_guarded Koan.CallInteraction.CCfg.Guard.wait_gate Koan.CallInteraction.CCfg.Guard.of_matched (fingerprint := "3587848087514785507")
A stronger gate and a stronger frame guard guard every pair that a weaker one guards. A guarded pair is matched, and every matched pair is guarded when the frame relation is universal. A pair of frames in the guard is matched and in the frame guard. A pair of waiting declarations in the guard is at the gate of its declaration, applied to the declaration's symbol, parameter types and result types.
:::

:::readable Koan.CallInteraction.CCfg.Guard.eq (fingerprint := "18352876337640288696")
In one module the pairs of equal configurations are guarded, under the equality relation and a gate that every phase has with itself, when values refine themselves: the source takes the target's own configuration.
:::

:::readable Koan.CallInteraction.CCfg.Guard.entry Koan.CallInteraction.CCfg.Guard.entryFor Koan.CallInteraction.CCfg.Guard.tailEntry Koan.CallInteraction.CCfg.Guard.tailEntryFor (fingerprint := "4370296807686320342")
An entry of an unchanged function on values and traced states that refine others starts a guarded pair of frames when the frame guard holds at the entry. The entry conditions that a call, a tail call and an invited callback supply are of this form, so each starts a guarded pair. A tail call's entry is taken at the states with the caller's frame left, as a call from there would start.
:::

:::readable Koan.CallbackWorld.Conditions.guard_wait (fingerprint := "10770816135922013009")
At a guarded pair of waiting declarations, the gate of a comparison is a boundary guard: the two phases are related, the target's traced state refines the source's, and the two calls let the same handles escape, in the same order.
:::
