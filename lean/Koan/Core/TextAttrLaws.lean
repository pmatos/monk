import Koan.Core.FloatOpTextLaws
import Koan.Core.StoreTextLaws

namespace Koan.Core

/-! # Attributes -/

/-- Decoding the flags of `add`, `sub` or `mul` gives them back. -/
theorem decodeWrap_attrs (f : WrapFlags) : decodeWrap f.attrs = some f := by
  obtain ⟨nuw, nsw⟩ := f
  cases nuw <;> cases nsw <;> rfl

/-- Flags decode only from their own spelling. -/
theorem attrs_of_decodeWrap {as : List Attr} {f : WrapFlags} (h : decodeWrap as = some f) :
    f.attrs = as := by
  unfold decodeWrap at h
  split at h <;> (try cases h) <;> rfl

/-- The flag of `sdiv` or `udiv` decodes only from its own spelling. -/
theorem attrs_of_decodeExact {as : List Attr} {e : Bool} (h : decodeExact as = some e) :
    (if e then [Attr.word "exact"] else []) = as := by
  unfold decodeExact at h
  split at h <;> (try cases h) <;> rfl

/-- Each predicate is found by its name. -/
theorem find_pred_name (p : Pred) : Pred.all.find? (·.name == p.name) = some p := by
  cases p <;> rfl

/-- A predicate found by a name has that name. -/
theorem name_of_find_pred {s : String} {p : Pred} (h : Pred.all.find? (·.name == s) = some p) :
    p.name = s := by
  simpa using List.find?_some h

/-- At every width but 1, a constant is written as a signed integer. -/
theorem constAttr_of_ne_one {w : Nat} (v : BitVec w) (h : w ≠ 1) :
    constAttr w v = .int v.toInt := by
  match w, h with
  | 0, _ => rfl
  | _ + 2, _ => rfl

/-- An `i1` constant is `1` or `0`. The proof checks both values with
`decide` (`docs/decisions/semantics-interpreter.md#bit-vector-proofs`). -/
theorem bitVec_one_cases (v : BitVec 1) : v = 1 ∨ v = 0 := by revert v; decide

/-! # Decoding what was encoded -/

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
