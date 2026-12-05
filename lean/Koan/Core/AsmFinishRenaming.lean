import Koan.Core.AsmCapabilities

/-! # Returning from matching assembly accesses

The same public reply gives renamed program values. Temporary handles expire
or escape on both sides according to the actual live writable destinations.
Freshly created allocations retain their corresponding ordered handles.
-/

namespace Koan.Core

open Memory

variable {N : Type} [DecidableEq N] {w : N → Nat} (μ : Nat → N) {R : Renaming N}
    {s t : TraceState N w} {xs ys : List (N × AllocId)}

omit [DecidableEq N] in
theorem AsmHandlesUnder.drop (h : AsmHandlesUnder R xs ys) (n : Nat) :
    AsmHandlesUnder R (xs.drop n) (ys.drop n) := by
  induction n generalizing xs ys with
  | zero => exact h
  | succ n ih =>
    cases xs with
    | nil => cases h; rfl
    | cons p xs =>
      obtain ⟨_, _, _, tail, rfl⟩ := h.cons
      exact ih tail

omit [DecidableEq N] in
theorem AsmHandlesUnder.append {as bs} (h : AsmHandlesUnder R xs ys) (g : AsmHandlesUnder R as bs) :
    AsmHandlesUnder R (xs ++ as) (ys ++ bs) := by
  unfold AsmHandlesUnder at h g ⊢
  rw [List.mapM_append, h, g]
  rfl

theorem AsmHandlesUnder.anyWritable (h : AsmHandlesUnder R xs ys) (mem : AsmMemoryUnder μ R s.mem t.mem)
    (writes : MemSet Nat) (fresh : Bool) :
    xs.any (asmWritable μ writes s.mem fresh) = ys.any (asmWritable μ writes t.mem fresh) := by
  induction xs generalizing ys with
  | nil => cases h; rfl
  | cons p xs ih =>
    obtain ⟨n,a⟩ := p
    obtain ⟨b, ys, mapped, tail, rfl⟩ := h.cons
    simp only [List.any_cons, mem.writable μ writes fresh mapped, ih tail]

omit [DecidableEq N] in
theorem asmPoisoned_rename {a b : DVal CoreDialect} (h : asmRenameValue μ R a = some b) :
    asmPoisoned a = asmPoisoned b := by
  obtain ⟨ty, v⟩ := a
  cases ty with
  | int _ | float _ _ => cases h; rfl
  | ptr n =>
    cases v with
    | poison => cases h; rfl
    | value p =>
      obtain ⟨q, _, done_⟩ := Option.bind_eq_some_iff.mp h
      cases done_
      rfl

omit [DecidableEq N] in
theorem asmPoisoned_renamed {as bs : List (DVal CoreDialect)} (h : as.mapM (asmRenameValue μ R) = some bs) :
    as.any asmPoisoned = bs.any asmPoisoned ∧ as.all asmPoisoned = bs.all asmPoisoned := by
  induction as generalizing bs with
  | nil => cases h; exact ⟨rfl, rfl⟩
  | cons a rest ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, value, bs, tail, rfl⟩ := h
    obtain ⟨any, all⟩ := ih tail
    simp only [List.any_cons, List.all_cons, asmPoisoned_rename μ value, any, all, and_self]

theorem asmEscapes_under (e : Effects Nat) {sv tv sa ta : TraceState N w}
    (initial : AsmStateUnder μ R s t) (views : AsmHandlesUnder R sv.escaped tv.escaped)
    (after : AsmStateUnder μ R sa ta) :
    asmEscapes μ e s sa (sa.escaped.drop sv.escaped.length) =
      asmEscapes μ e t ta (ta.escaped.drop tv.escaped.length) := by
  have fresh : AsmHandlesUnder R (sa.escaped.drop sv.escaped.length) (ta.escaped.drop tv.escaped.length) := by
    rw [views.length]
    exact after.handles.drop _
  unfold asmEscapes
  cases e.writes <;> first | rfl | rename_i ms
  all_goals try cases ms
  all_goals simp only [initial.handles.anyWritable μ initial.mem, fresh.anyWritable μ after.mem]

theorem finishAsm_under {b rs xs ys sv tv sa ta vs target reply}
    (args : xs.mapM (asmRenameValue μ R) = some ys)
    (initial : AsmStateUnder μ R s t) (views : AsmHandlesUnder R sv.escaped tv.escaped)
    (after : AsmStateUnder μ R sa ta)
    (done_ : finishAsm μ b rs ys t tv ta reply = some (vs,target)) :
    ∃ src source, finishAsm μ b rs xs s sv sa reply = some (src,source) ∧
      src.mapM (asmRenameValue μ R) = some vs ∧ AsmStateUnder μ R source target := by
  unfold finishAsm at done_ ⊢
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at done_ ⊢
  obtain ⟨v, read, p, permitted, finished⟩ := done_
  cases finished
  obtain ⟨src, readS, values⟩ := after.handles.readReply μ rs reply read
  obtain ⟨any, all⟩ := asmPoisoned_renamed μ values
  have valid := (asmPoisoned_renamed μ args).1
  refine ⟨src, _, ⟨src, readS, p, ?_, rfl⟩, values, ⟨after.mem, ?_⟩⟩
  · simpa only [valid, any, all] using permitted
  · have esc := asmEscapes_under μ b.decl.effects initial views after
    rw [esc]
    split <;> first | exact after.handles | skip
    rw [← views.length]
    exact initial.handles.append (after.handles.drop _)

end Koan.Core
