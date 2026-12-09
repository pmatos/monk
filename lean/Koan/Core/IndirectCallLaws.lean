import Koan.Core.Semantics
import Koan.Execution.Morphism
import Koan.Execution.Propagation

/-!
# Indirect calls across execution models
-/

namespace Koan.Core

variable {μ ν : Type → Type} [Monad μ] [Monad ν] [MonadChoice μ] [MonadChoice ν] [MonadUB μ]
  [MonadUB ν] (φ : MonadMorphism μ ν) (hk : φ.KeepsChoiceUB)

include hk in
/-- Resolving a callee is deterministic and can only return or produce UB. -/
theorem pickIn_map (L : RunItems) (zm : {α : Type} → Op → μ α) (zn : {α : Type} → Op → ν α)
    (hz : ∀ {α : Type} (op : Op), φ.map (zm op : μ α) = zn op) (op : Op) (ok : Name → Bool)
    (args : HVector toType (Koan.sig (d := CoreDialect) op)) :
    φ.map (Op.pickIn L @zm op ok args) = Op.pickIn L @zn op ok args := by
  cases op <;> try exact hz _
  all_goals
    cases args with
    | cons p rest =>
      simp only [Op.pickIn]
      cases indirectTarget L ok p with
      | ok => exact φ.map_pure _
      | error => exact hk.ub _

/-- Run the deterministic pick in the set model. -/
def indirectSet (L : RunItems) (ok : Name → Bool) (p : PoisonOr Memory.Pointer) : SetM Name :=
  match indirectTarget L ok p with
  | .ok s => pure s
  | .error reason => MonadUB.ub reason

theorem indirectSet_callable {L : RunItems} {ok : Name → Bool} {p : PoisonOr Memory.Pointer}
    {s : Name} (picked : indirectSet L ok p (.ok s)) : ok s = true := by
  unfold indirectSet at picked
  cases he : indirectTarget L ok p with
  | ok name => rw [he] at picked; cases picked; exact callable_of_indirectTarget he
  | error reason => rw [he] at picked; cases picked

/-- The state-free core semantics can only pick a name accepted at the call site. -/
theorem setPicked_callable (op : Op) (hc : callee? (d := CoreDialect) op = some .picked)
    (ok : Name → Bool) (args : HVector toType (Koan.sig (d := CoreDialect) op)) (s : Name) :
    DialectDenote.pick (d := CoreDialect) (m := SetM) op ok args (.ok s) → ok s = true := by
  rcases (Op.picked_iff op).1 hc with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;>
  · cases args with
    | cons p xs => exact indirectSet_callable

theorem indirectSet_mono (L : RunItems) {ok ok' : Name → Bool} (hk : ∀ s, ok s = true → ok' s = true)
    {p q : PoisonOr Memory.Pointer} (hp : p.IsRefinedBy q) :
    SetM.IsRefinedBy Eq (indirectSet L ok p) (indirectSet L ok' q) := by
  intro event he
  cases h : indirectTarget L ok p with
  | error reason => exact ⟨.ub reason, by simp only [indirectSet, h]; rfl, trivial⟩
  | ok name =>
    have h' := indirectTarget_mono hk hp h
    simp only [indirectSet, h'] at he
    cases he
    exact ⟨.ok name, by simp only [indirectSet, h]; rfl, rfl⟩

theorem op_pickMonotone (op : Op) (hc : callee? (d := CoreDialect) op = some .picked) :
    PickMonotone (d := CoreDialect) op := by
  rcases (Op.picked_iff op).1 hc with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;>
  · intro ok ok' hk args args' hargs
    cases args with
    | cons p xs =>
      cases args' with
      | cons q ys => exact indirectSet_mono .empty hk hargs.1

end Koan.Core
