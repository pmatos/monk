import Koan.Core.Text

/-!
The shape of the integer arithmetic, pointer offset and width-conversion
operations recovered from their text.
-/

namespace Koan.Core

/-- The width of a binary op is found only at two `iN` operands and one
`iN` result. -/
theorem binWidth_eq {ts rs : List Ty} {w : Nat} (h : binWidth ts rs = some w) :
    ts = [.int w, .int w] ∧ rs = [.int w] := by
  unfold binWidth at h
  split at h
  · split at h
    · cases h
      rename_i hw
      obtain ⟨rfl, rfl⟩ := hw
      exact ⟨rfl, rfl⟩
    · cases h
  · cases h

/-- A binary op with flags decodes only at two `iN` operands and one `iN`
result, from attributes that its flags decode from. -/
theorem binOp_eq {α : Type} {dec : List Attr → Option α} {mk : Nat → α → Op}
    {as : List Attr} {ts rs : List Ty} {o : Op}
    (h : (do pure (mk (← binWidth ts rs) (← dec as))) = some o) :
    ∃ w f, ts = [.int w, .int w] ∧ rs = [.int w] ∧ dec as = some f ∧ o = mk w f := by
  obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨f, hf, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  obtain ⟨rfl, rfl⟩ := binWidth_eq hw
  exact ⟨w, f, rfl, rfl, hf, rfl⟩

/-- An op without attributes decodes only from none. -/
theorem bare_eq {as : List Attr} {op : Option Op} {o : Op} (h : bare as op = some o) :
    as = [] ∧ op = some o := by
  unfold bare at h
  split at h
  · rename_i ha
    exact ⟨List.isEmpty_iff.mp ha, h⟩
  · cases h

/-- A width change decodes only from one `iM` operand and one `iN` result,
without attributes. -/
theorem decodeCast_eq {mk : Nat → Nat → Op} {as : List Attr} {ts rs : List Ty} {o : Op}
    (h : decodeCast mk as ts rs = some o) :
    ∃ m n, as = [] ∧ ts = [.int m] ∧ rs = [.int n] ∧ o = mk m n := by
  unfold decodeCast at h
  split at h
  · obtain ⟨rfl, h⟩ := bare_eq h
    cases h
    exact ⟨_, _, rfl, rfl, rfl, rfl⟩
  · cases h

/-- Each op found in `plainBinOps` has the name it was found by, no
attributes, two `iN` operands and one `iN` result. -/
theorem plainBinOps_lookup {n : String} {mk : Nat → Op} (h : plainBinOps.lookup n = some mk)
    (w : Nat) : (mk w).name = n ∧ (mk w).attrs = [] ∧ (mk w).sig = [i w, i w] ∧
      (mk w).returnTypes = [i w] := by
  simp only [plainBinOps, List.lookup] at h
  repeat (split at h; (cases h; rename_i hn; cases beq_iff_eq.mp hn; exact ⟨rfl, rfl, rfl, rfl⟩))
  cases h

/-- `ptradd` decodes only from its own name, no attributes, a pointer and
an integer, and a pointer of the same memory. -/
theorem decodePtrAdd_eq {as : List Attr} {ts rs : List Ty} {op : Op}
    (h : decodePtrAdd as ts rs = some op) :
    op.name = "ptradd" ∧ op.attrs = as ∧ op.sig = ts ∧ op.returnTypes = rs := by
  unfold decodePtrAdd at h
  split at h
  · split at h
    · rename_i hn
      subst hn
      obtain ⟨rfl, h⟩ := bare_eq h
      cases h
      exact ⟨rfl, rfl, rfl, rfl⟩
    · cases h
  · cases h

end Koan.Core
