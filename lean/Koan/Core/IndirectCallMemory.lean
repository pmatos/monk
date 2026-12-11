import Koan.Core.Poison
import Koan.Core.MemRules
import Koan.Execution.MemoryTotal
import Koan.Execution.MemoryOpRefine
import Koan.Execution.MemoryFinite

/-!
# Resolving a function pointer with memory

The resolver reads the module's table. It returns one name or reports UB,
and preserves the memories from which the call or tail call started.
-/

namespace Koan.Core

open Memory

variable {N : Type} [DecidableEq N] (lay : N → MemLayout) (ρ : Mem → N) (L : RunItems)

theorem indirect_pick_lift (ts rs : List Ty) (ok : Name → Bool) (p : PoisonOr Pointer)
    (xs : HVector toType ts) :
    letI := memDenoteAt lay ρ L
    DialectDenote.pick (d := CoreDialect) (m := StateT (Memories N (unitsOf lay)) SetM) (.callIndirect ts rs : Op)
        ok (.cons p xs) = StateT.lift (indirectSet (L.placeFunctions ρ) ok p) := by
  change (match indirectTarget (L.placeFunctions ρ) ok p with
    | .ok name => pure name
    | .error reason => MonadUB.ub reason : StateT (Memories N (unitsOf lay)) SetM Name) = _
  unfold indirectSet
  cases indirectTarget (L.placeFunctions ρ) ok p with
  | ok name => exact ((MonadMorphism.liftState SetM _).map_pure name).symm
  | error reason =>
    exact ((MonadMorphism.liftState_keeps _ fun r f => SetM.ub_bind r f).ub reason).symm

/-- An indirect tail call resolves its callee as an indirect call does. -/
theorem tail_pick_lift (ts : List Ty) (ok : Name → Bool) (p : PoisonOr Pointer)
    (xs : HVector toType ts) :
    letI := memDenoteAt lay ρ L
    DialectDenote.pick (d := CoreDialect) (m := StateT (Memories N (unitsOf lay)) SetM) (.tailCallIndirect ts : Op)
        ok (.cons p xs) = StateT.lift (indirectSet (L.placeFunctions ρ) ok p) := by
  change (match indirectTarget (L.placeFunctions ρ) ok p with
    | .ok name => pure name
    | .error reason => MonadUB.ub reason : StateT (Memories N (unitsOf lay)) SetM Name) = _
  unfold indirectSet
  cases indirectTarget (L.placeFunctions ρ) ok p with
  | ok name => exact ((MonadMorphism.liftState SetM _).map_pure name).symm
  | error reason =>
    exact ((MonadMorphism.liftState_keeps _ fun r f => SetM.ub_bind r f).ub reason).symm

/-- A poison-propagating operation never selects a callee. -/
theorem Op.notPicked_of_propagates {op : Op}
    (h : op.poisonClass = .propagates) :
    callee? (d := CoreDialect) op ≠ some .picked := by
  intro hp
  rcases (Op.picked_iff op).1 hp with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> cases h

theorem op_memPickTotal (op : Op) (hc : callee? (d := CoreDialect) op = some .picked) :
    MemPickTotal (d := CoreDialect) op := by
  rcases (Op.picked_iff op).1 hc with ⟨ts, rs, rfl⟩ | ⟨ts, rfl⟩ <;>
    intro N _ lay ρ L ok args <;> cases args with
    | cons p xs =>
      first
        | rw [indirect_pick_lift lay ρ L ts rs ok p xs]
        | rw [tail_pick_lift lay ρ L ts ok p xs]
      apply hasOutcome_lift
      unfold indirectSet
      cases indirectTarget (L.placeFunctions ρ) ok p with
      | ok name => exact ⟨.ok name, rfl⟩
      | error reason => exact ⟨.ub reason, rfl⟩

theorem op_memPickMonotone (op : Op) (hc : callee? (d := CoreDialect) op = some .picked) :
    MemPickMonotone (d := CoreDialect) op := by
  rcases (Op.picked_iff op).1 hc with ⟨ts, rs, rfl⟩ | ⟨ts, rfl⟩ <;>
    intro N _ lay ρ L ok ok' hk args args' hr <;> cases args with
    | cons p xs =>
      cases args' with
      | cons q ys =>
        first
          | rw [indirect_pick_lift lay ρ L ts rs ok p xs, indirect_pick_lift lay ρ L ts rs ok' q ys]
          | rw [tail_pick_lift lay ρ L ts ok p xs, tail_pick_lift lay ρ L ts ok' q ys]
        exact StateRefinedBy.lift (indirectSet_mono (L.placeFunctions ρ) hk hr.1)

theorem picked_callable (op : Op) (hc : callee? (d := CoreDialect) op = some .picked)
    (ok : Name → Bool) (args : HVector toType (Koan.sig (d := CoreDialect) op))
    (S : Memories N (unitsOf lay)) (s : Name) (S' : Memories N (unitsOf lay)) :
    letI := memDenoteAt lay ρ L
    DialectDenote.pick (d := CoreDialect) (m := StateT (Memories N (unitsOf lay)) SetM) op ok args S (.ok (s, S')) → ok s = true := by
  rcases (Op.picked_iff op).1 hc with ⟨ts, rs, rfl⟩ | ⟨ts, rfl⟩ <;> cases args with
  | cons p xs =>
    intro h
    first
      | rw [indirect_pick_lift lay ρ L ts rs ok p xs] at h
      | rw [tail_pick_lift lay ρ L ts ok p xs] at h
    rcases (SetM.lift_apply _ _ _).1 h with ⟨name, result, he⟩ | ⟨_, _, he⟩ <;> cases he
    exact indirectSet_callable result

theorem indirectSet_finite (ok : Name → Bool) (p : PoisonOr Pointer) :
    (indirectSet L ok p).FinitelyMany := by
  unfold indirectSet
  cases indirectTarget L ok p with
  | ok name => exact ⟨[name], fun _ h => by cases h; exact List.mem_singleton_self _⟩
  | error => exact ⟨[], fun _ h => nomatch h⟩

end Koan.Core
