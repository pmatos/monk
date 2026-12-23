import Koan.Core.CallText

/-!
# A direct call's markers read back

`decodeCall` reads back exactly what `Op.attrs` writes for a direct call,
and what it reads is written that way.
-/

namespace Koan.Core

theorem decodeByvalSites_map (bv : List (Nat × String)) :
    decodeByvalSites (bv.map byvalSiteAttr) = some bv := by
  induction bv with
  | nil => rfl
  | cons m bv ih =>
    obtain ⟨i, l⟩ := m
    simp [decodeByvalSites, byvalSiteAttr, ih]

theorem decodeByvalSites_eq : ∀ {as : List Attr} {bv : List (Nat × String)},
    decodeByvalSites as = some bv → as = bv.map byvalSiteAttr
  | [], bv, h => by cases h; rfl
  | a :: as, bv, h => by
    unfold decodeByvalSites at h
    split at h
    · rename_i i l
      split at h
      · rename_i hi
        obtain ⟨bv', h', rfl⟩ := Option.map_eq_some_iff.mp h
        simp [byvalSiteAttr, Int.toNat_of_nonneg hi, decodeByvalSites_eq h']
      · cases h
    · cases h

theorem decodeCall_attrs (f : String) (ts rs : List Ty) (bv : List (Nat × String)) :
    decodeCall (.sym f :: bv.map byvalSiteAttr) ts rs = some (.call f ts rs bv) := by
  simp [decodeCall, decodeByvalSites_map]

theorem decodeCall_eq {as : List Attr} {ts rs : List Ty} {o : Op}
    (h : decodeCall as ts rs = some o) :
    ∃ f bv, o = .call f ts rs bv ∧ as = .sym f :: bv.map byvalSiteAttr := by
  unfold decodeCall at h
  split at h
  · obtain ⟨bv, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_, bv, rfl, by rw [decodeByvalSites_eq hb]⟩
  · cases h

theorem byvalSiteAttrs_writable (bv : List (Nat × String)) :
    Attr.AllWritable (bv.map byvalSiteAttr) := by
  induction bv with
  | nil => trivial
  | cons m bv ih => exact ⟨⟨by decide, trivial, trivial, trivial⟩, ih⟩

end Koan.Core
