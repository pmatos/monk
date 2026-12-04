import Koan.Core.AsmPrimitive
import Koan.Core.Poison
import Koan.Execution.EffectLaws

/-!
# Assembly's undefined behavior and poison effects

The permitted answers are checked at the actual result types in both
the ordered and the keyed world. Forgetting the trace cannot introduce a
possibility the declaration denied.
-/

namespace Koan.Core

open Memory

variable {N : Type} [DecidableEq N] {w : N → Nat} (μ : Nat → N)

theorem traceAsm_ub_effect {b : AsmBlock} {oracle : AsmOracle N} {rs args}
    {s : TraceState N w} {r tr} (h : traceAsm μ oracle b rs args s (.error (r, tr))) :
    b.decl.effects.mayUB = true := by
  unfold traceAsm at h
  split at h
  · rcases h with ⟨_, _, _, _, h⟩ | ⟨_, hu, _⟩
    · cases h
    · exact hu
  · dsimp only at h
    split at h
    · exact h.elim
    · exact h.1
    · obtain ⟨_, _, _, he⟩ := h
      cases he

theorem asmGuard_true {p : Prop} [Decidable p] {u : Unit} (h : guard (f := Option) p = some u) : p := by
  by_cases hp : p
  · exact hp
  · simp [guard, hp] at h

/-- The permission on the typed returned values is independent of how the
answer used handles or updated memory. -/
theorem finishAsm_values {b : AsmBlock} {rs args} {s view after : TraceState N w} {reply vs st}
    (h : finishAsm μ b rs args s view after reply = some (vs, st)) :
    (if args.any asmPoisoned then vs.all asmPoisoned
      else b.decl.effects.mayPoison || !vs.any asmPoisoned) = true := by
  unfold finishAsm at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, hg, hguard, h⟩ := h
  cases h
  have hg := asmGuard_true hguard
  split at hg <;> rename_i hh <;> simpa only [hh, Bool.false_eq_true, ↓reduceIte] using hg

/-- A returned response, whether keyed or ordered, passed the same result
policy after its actions ran. -/
theorem traceAsm_values {b : AsmBlock} {oracle : AsmOracle N} {rs args vs tr}
    {s after : TraceState N w} (h : traceAsm μ oracle b rs args s (.ok (vs, tr, after))) :
    (if args.any asmPoisoned then vs.all asmPoisoned
      else b.decl.effects.mayPoison || !vs.any asmPoisoned) = true := by
  unfold traceAsm at h
  split at h
  · rcases h with ⟨a, _, _, hr, he⟩ | ⟨_, _, he⟩
    · cases he
      simp only [answerAsm, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
      obtain ⟨_, _, hf⟩ := hr
      exact finishAsm_values μ hf
    · cases he
  · dsimp only at h
    split at h
    · exact h.elim
    · cases h.2
    · obtain ⟨_, _, hr, he⟩ := h
      cases he
      simp only [answerPureAsm, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
      obtain ⟨_, _, _, _, hf⟩ := hr
      exact finishAsm_values μ hf

theorem asmPoisoned_iff (v : DVal CoreDialect) : asmPoisoned v = true ↔ Ty.IsPoison v.2 := by
  obtain ⟨t, x⟩ := v
  cases t <;> cases x <;> simp [asmPoisoned, Ty.IsPoison] <;> rfl

theorem asmAnyPoison_iff {ts : List Ty} (vs : HVector toType ts) :
    vs.toDVals.any asmPoisoned = true ↔ vs.Any TyPoison.IsPoison := by
  induction vs with
  | nil => simp [HVector.Any, HVector.toDVals]
  | @cons t _ v vs ih =>
    simp only [HVector.toDVals, List.any_cons, Bool.or_eq_true, HVector.Any, ih]
    exact or_congr (asmPoisoned_iff ⟨t, v⟩) Iff.rfl

end Koan.Core
