import Koan.Core.AsmHandleRenaming

/-! # Reading typed replies across allocation numberings

A response pointer is a public handle. Giving it back to the program restores
the allocation of that execution, preserving its memory number and offset.
-/

namespace Koan.Core

open Memory

variable {N : Type} [DecidableEq N] {w : N → Nat} (μ : Nat → N) {R : Renaming N}
  {xs ys : List (N × AllocId)} {s t : TraceState N w}

omit [DecidableEq N] in
theorem AsmHandlesUnder.get (h : AsmHandlesUnder R xs ys) (i : Nat) :
    (xs[i]?).bind (fun p => (p.1, ·) <$> R p.1 p.2) = ys[i]? := by
  induction xs generalizing ys i with
  | nil => cases h; rfl
  | cons p as ih =>
    obtain ⟨x, a⟩ := p
    obtain ⟨b, bs, mapped, rest, rfl⟩ := h.cons
    cases i with
    | zero => simp [mapped]
    | succ i => simpa only [List.getElem?_cons_succ] using ih rest i

theorem AsmHandlesUnder.readPtr (h : AsmHandlesUnder R s.escaped t.escaped) (n : Nat) (p : Pointer) :
    ((s.fromWorldPtr μ n p).bind (asmRenamePtr μ R n) = t.fromWorldPtr μ n p) ∧
    (s.fromWorldPtr μ n p).isSome = (t.fromWorldPtr μ n p).isSome := by
  obtain ⟨prov, off⟩ := p
  cases prov with
  | none => exact ⟨rfl, rfl⟩
  | some i =>
    have at_ := h.get i
    cases src : s.escaped[i]? with
    | none =>
      simp only [src, Option.bind_none] at at_
      simp [TraceState.fromWorldPtr, src, ← at_]
    | some pair =>
      obtain ⟨x, a⟩ := pair
      obtain ⟨b, mapped⟩ : ∃ b, R x a = some b := by
        cases mapped : R x a with
        | some b => exact ⟨b, rfl⟩
        | none =>
          simp [src, mapped] at at_
          have inSource := (List.getElem?_eq_some_iff.mp src).1
          have same := h.length
          omega
      simp [src, mapped] at at_
      by_cases named : x = μ n
      · subst x
        simp [TraceState.fromWorldPtr, src, ← at_, asmRenamePtr, mapped]
      · simp [TraceState.fromWorldPtr, src, ← at_, named]

theorem AsmHandlesUnder.readValue (h : AsmHandlesUnder R s.escaped t.escaped) (v : DVal CoreDialect) :
    asmRenameValue μ R (HasPtrs.map (s.fromWorldPtr μ) v) =
      some (HasPtrs.map (t.fromWorldPtr μ) v) := by
  obtain ⟨ty, val⟩ := v
  cases ty with
  | int _ | float _ _ => rfl
  | ptr n =>
    cases val with
    | poison => rfl
    | value p =>
      have ⟨pair, present⟩ := h.readPtr μ n p
      cases src : s.fromWorldPtr μ n p with
      | none =>
        have dst : t.fromWorldPtr μ n p = none := by simpa [src] using pair.symm
        simp [HasPtrs.map, TyPointers.map, Ty.mapPtrs, PoisonOr.mapPtr, src, dst, asmRenameValue]
      | some q =>
        cases dst : t.fromWorldPtr μ n p with
        | none => simp [src, dst] at present
        | some z =>
          have mapped : asmRenamePtr μ R n q = some z := by simpa [src, dst] using pair
          simp [HasPtrs.map, TyPointers.map, Ty.mapPtrs, PoisonOr.mapPtr, src, dst, asmRenameValue, mapped]

theorem AsmHandlesUnder.readValues (h : AsmHandlesUnder R s.escaped t.escaped)
    (vs : List (DVal CoreDialect)) :
    (HasPtrs.map (s.fromWorldPtr μ) vs).mapM (asmRenameValue μ R) =
      some (HasPtrs.map (t.fromWorldPtr μ) vs) := by
  change (vs.map (HasPtrs.map (s.fromWorldPtr μ))).mapM _ = some (vs.map (HasPtrs.map _))
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [List.mapM_cons, h.readValue μ v, ih]

theorem AsmHandlesUnder.readReply (h : AsmHandlesUnder R s.escaped t.escaped) (rs : List Ty)
    (reply : Reply) {vs} (accepted : Core.readReply μ t rs reply = some vs) :
    ∃ src, Core.readReply μ s rs reply = some src ∧ src.mapM (asmRenameValue μ R) = some vs := by
  have guardEq : (fun q : Nat × Pointer => (s.fromWorldPtr μ q.1 q.2).isSome) =
      (fun q => (t.fromWorldPtr μ q.1 q.2).isSome) := funext fun q => (h.readPtr μ q.1 q.2).2
  unfold Core.readReply at accepted ⊢
  rw [guardEq]
  split at accepted <;> rename_i cond
  · rw [ite_eq_left cond]
    cases accepted
    exact ⟨_, rfl, h.readValues μ reply⟩
  · cases accepted

end Koan.Core
