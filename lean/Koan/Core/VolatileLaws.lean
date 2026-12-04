import Koan.Core.VolatileRule
import Koan.Memory.EncodeLaws

/-!
# Refinement of volatile access rules

Refining a successful load's operands and state keeps its access valid and
admits the same answer. Refining a stored value preserves its encoding. The
target can refine the store when both values hand out the same handles. A
fault in the source occurs before any event.
-/

namespace Koan.Core

open Memory

variable {N : Type} [DecidableEq N] (lay : N → MemLayout) (μ : Nat → N)

/-- The same escaped handles read a volatile reply in the same way. -/
theorem readVolatileReply_congr {w : N → Nat} {s s' : TraceState N w} (hs : s.escaped = s'.escaped)
    (t : Ty) (a : Reply × List WorldAct) : readVolatileReply μ s t a = readVolatileReply μ s' t a := by
  obtain ⟨r, ws⟩ := a
  cases ws
  · simp only [readVolatileReply, readReply, TraceState.fromWorldPtr_congr μ hs]
  · rfl

/-- A volatile load on refining operands from refining states allows the
same typed world reply, with the same handles translated to local ids. -/
theorem volatileLoadStep_isRefinedBy (n : Nat) (t : Ty) (align : Option Nat)
    {p p' : PoisonOr Pointer} (hp : p ⊑ p') :
    TraceRefinedBy (HVector.Forall₂ TyRefinement.IsRefinedBy)
      (VolatileStep.run (volatileLoadStep lay μ n t align p))
      (VolatileStep.run (volatileLoadStep lay μ n t align p')) := by
  intro s s' hs e' he'
  cases p with
  | poison => exact ⟨_, rfl, TraceEnd.Allows.of_ub poisonPointer e'⟩
  | value loc =>
    cases p' with
    | poison => exact (hp : False).elim
    | value loc' =>
      obtain rfl : loc = loc' := hp
      let shape := allocaShape lay μ t 1 align n
      rcases hs.1.load (μ n) loc shape.1 shape.2 with ⟨f, hf, _⟩ | ⟨us, us', hu, hu', _⟩
      · dsimp only [shape] at hf
        exact ⟨_, by simp [VolatileStep.run, volatileLoadStep, hf], TraceEnd.Allows.of_ub f.reason e'⟩
      · dsimp only [shape] at hu hu'
        simp only [VolatileStep.run, volatileLoadStep, hu'] at he'
        obtain ⟨a, vs, s'', hk, rfl⟩ := he'
        obtain ⟨result, hr, h⟩ := Option.map_eq_some_iff.mp hk
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        refine ⟨.ok (result, [⟨Event.ofVolatileLoad μ s n loc t, a⟩], s), ?_, HVector.forall₂_refl (fun x => Ty.isRefinedBy_refl x) _,
          ⟨⟨Event.ofVolatileLoad_isRefinedBy μ hs n loc t, rfl⟩, trivial⟩, hs⟩
        simp only [VolatileStep.run, volatileLoadStep, hu]
        exact ⟨a, _, s, by simp [readVolatileReply_congr μ hs.2, hr], rfl⟩

omit [DecidableEq N] in
/-- Encoding a stored value preserves refinement for each core type. -/
theorem volatileStoreUnits_isRefinedBy (n : Nat) {t : Ty} {v v' : ⟦t⟧}
    (hv : t.IsRefinedBy v v') :
    volatileStoreUnits lay μ n ⟨t, v⟩ ⊑ volatileStoreUnits lay μ n ⟨t, v'⟩ := by
  cases t with
  | int _ | float _ _ => exact encodeInt_isRefinedBy _ hv
  | ptr m => exact encodePtr_isRefinedBy m _ _ hv

/-- A volatile store is monotone on refining inputs when both values hand
out the same handles. Its check and memory update use the ordinary store. -/
theorem volatileStoreStep_isRefinedBy (n : Nat) {t : Ty} {v v' : ⟦t⟧}
    (hv : t.IsRefinedBy v v') (align : Option Nat) {p p' : PoisonOr Pointer} (hp : p ⊑ p')
    {s s' : TraceState N (unitsOf lay)} (hs : s ⊑ s')
    (handles : (s.escapePtrs μ (t.ptrs v)).escaped = (s'.escapePtrs μ (t.ptrs v')).escaped) :
    ∀ e', VolatileStep.run (volatileStoreStep lay μ n ⟨t, v'⟩ align p') s' e' →
      ∃ e, VolatileStep.run (volatileStoreStep lay μ n ⟨t, v⟩ align p) s e ∧
        TraceEnd.Allows (HVector.Forall₂ TyRefinement.IsRefinedBy) e e' := by
  intro e' he'
  cases p with
  | poison => exact ⟨_, rfl, TraceEnd.Allows.of_ub poisonStorePointer e'⟩
  | value loc =>
    cases p' with
    | poison => exact (hp : False).elim
    | value loc' =>
      obtain rfl : loc = loc' := hp
      let al := align.getD (t.defaultAlign lay μ n)
      rcases hs.1.store (μ n) loc (volatileStoreUnits_isRefinedBy lay μ n hv) al with
        ⟨f, hf, _⟩ | ⟨mem, mem', hm, hm', hmem⟩
      · dsimp only [al] at hf
        exact ⟨_, by simp [VolatileStep.run, volatileStoreStep, hf], TraceEnd.Allows.of_ub f.reason e'⟩
      · dsimp only [al] at hm hm'
        simp only [VolatileStep.run, volatileStoreStep, hm'] at he'
        obtain ⟨⟨r, ws⟩, vs, s'', hk, rfl⟩ := he'
        cases r <;> cases ws <;> cases hk
        have hact := volatileStoreAct_isRefinedBy μ hs n loc
          (show (⟨t, v⟩ : DVal CoreDialect) ⊑ ⟨t, v'⟩ from ⟨rfl, hv⟩) handles
        let access := volatileStoreAct μ s n loc ⟨t, v⟩
        refine ⟨.ok (.nil, [access.1], { access.2 with mem }), ?_, trivial, ⟨hact.1, trivial⟩, hmem, hact.2.2⟩
        simp only [VolatileStep.run, volatileStoreStep, hm]
        exact ⟨([], []), _, _, rfl, rfl⟩

end Koan.Core
