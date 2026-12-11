import Koan.Core.AllocaTextLaws

/-!
# Indirect call signatures read back
-/

namespace Koan.Core

theorem matchesCallTypes_iff (as : List Attr) (ts : List Ty) :
    matchesCallTypes as ts = true ↔ ts.map Ty.attr = as := by
  induction as generalizing ts with
  | nil => cases ts <;> simp [matchesCallTypes]
  | cons a as ih =>
    cases ts with
    | nil => simp [matchesCallTypes]
    | cons t ts =>
      simp only [matchesCallTypes, Bool.and_eq_true, beq_iff_eq, ih, List.map_cons, List.cons.injEq]
      constructor
      · rintro ⟨h, rfl⟩
        exact ⟨Ty.attr_decodeAny h, rfl⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨Ty.decodeAny_attr t, rfl⟩

theorem decodeIndirectCall_attrs (ts rs : List Ty) :
    decodeIndirectCall (indirectCallAttrs ts rs) (.ptr 0 :: ts) rs = some (.callIndirect ts rs) := by
  simp [decodeIndirectCall, indirectCallAttrs, matchesCallTypes_iff]

theorem decodeIndirectCall_eq {as : List Attr} {ts rs : List Ty} {o : Op}
    (h : decodeIndirectCall as ts rs = some o) :
    ∃ ps, o = .callIndirect ps rs ∧ as = indirectCallAttrs ps rs ∧ ts = .ptr 0 :: ps := by
  unfold decodeIndirectCall at h
  split at h
  · split at h
    · rename_i hps
      simp only [Bool.and_eq_true, matchesCallTypes_iff] at hps
      rcases hps with ⟨hp, hq⟩
      cases h
      exact ⟨_, rfl, by simp [indirectCallAttrs, hp, hq], rfl⟩
    · cases h
  · cases h

theorem indirectCallAttrs_writable (ts rs : List Ty) : Attr.AllWritable (indirectCallAttrs ts rs) := by
  have wr (xs : List Ty) : Attr.AllWritable (xs.map Ty.attr) := by
    induction xs with
    | nil => trivial
    | cons x xs ih => exact ⟨Ty.attr_writable x, ih⟩
  exact ⟨⟨by decide, wr ts⟩, ⟨by decide, wr rs⟩, trivial⟩

theorem decodeTailCallIndirect_attrs (ts : List Ty) :
    decodeTailCallIndirect (tailCallAttrs ts) (.ptr 0 :: ts) [] = some (.tailCallIndirect ts) := by
  simp [decodeTailCallIndirect, tailCallAttrs, matchesCallTypes_iff]

theorem decodeTailCallIndirect_eq {as : List Attr} {ts rs : List Ty} {o : Op}
    (h : decodeTailCallIndirect as ts rs = some o) :
    ∃ ps, o = .tailCallIndirect ps ∧ as = tailCallAttrs ps ∧ ts = .ptr 0 :: ps ∧ rs = [] := by
  unfold decodeTailCallIndirect at h
  split at h
  · split at h
    · rename_i hps
      rw [matchesCallTypes_iff] at hps
      cases h
      exact ⟨_, rfl, by simp [tailCallAttrs, hps], rfl, rfl⟩
    · cases h
  · cases h

theorem tailCallAttrs_writable (ts : List Ty) : Attr.AllWritable (tailCallAttrs ts) := by
  have wr (xs : List Ty) : Attr.AllWritable (xs.map Ty.attr) := by
    induction xs with
    | nil => trivial
    | cons x xs ih => exact ⟨Ty.attr_writable x, ih⟩
  exact ⟨⟨by decide, wr ts⟩, trivial⟩

end Koan.Core
