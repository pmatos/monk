import Koan.Core.AsmRenaming

/-! # Public handles across private allocation numberings

Each public ordinal still denotes the corresponding allocation. The keyed
oracle's references to existing operands and to fresh allocations therefore
resolve to the same external actions before a reply is applied.
-/

namespace Koan.Core

open Memory

variable {N : Type} [DecidableEq N] {w : N → Nat} (μ : Nat → N) {R : Renaming N}
  {xs ys : List (N × AllocId)} {s t : TraceState N w}

omit [DecidableEq N] in
theorem AsmHandlesUnder.cons {x : N} {a as bs} (h : AsmHandlesUnder R ((x,a)::as) bs) :
    ∃ b bs', R x a = some b ∧ AsmHandlesUnder R as bs' ∧ bs = (x,b)::bs' := by
  cases mapped : R x a with
  | none => simp [AsmHandlesUnder, List.mapM_cons, mapped] at h
  | some b =>
    simp [AsmHandlesUnder, List.mapM_cons, mapped, Option.bind_eq_some_iff] at h
    obtain ⟨bs', rest, rfl⟩ := h
    exact ⟨b, bs', rfl, rest, rfl⟩

omit [DecidableEq N] in
theorem AsmHandlesUnder.length (h : AsmHandlesUnder R xs ys) : xs.length = ys.length := by
  induction xs generalizing ys with
  | nil => cases h; rfl
  | cons p as ih =>
    obtain ⟨b, bs, _, rest, rfl⟩ := h.cons
    simp [ih rest]

theorem AsmHandlesUnder.index (inj : R.Injective) (h : AsmHandlesUnder R xs ys) {x a b}
    (value : R x a = some b) : xs.idxOf? (x,a) = ys.idxOf? (x,b) := by
  induction xs generalizing ys with
  | nil => cases h; rfl
  | cons p as ih =>
    obtain ⟨y,c⟩ := p
    obtain ⟨d, bs, mapped, rest, rfl⟩ := h.cons
    by_cases mem : y = x
    · subst y
      by_cases same : c = a
      · subst c
        have := mapped.symm.trans value
        cases this
        simp [List.idxOf?_cons]
      · have diff : d ≠ b := fun he => same (inj x c a b (he ▸ mapped) value)
        simp [List.idxOf?_cons, same, diff, ih rest, beq_iff_eq]
    · simp [List.idxOf?_cons, mem, ih rest, beq_iff_eq]

theorem AsmRef.handle_under (inj : R.Injective) (handles : AsmHandlesUnder R s.escaped t.escaped)
    (start : Nat) {a b : AsmRef} (mapped : a.rename μ R = some b) :
    a.handle μ start s = b.handle μ start t := by
  cases a with
  | existing n a =>
    simp only [rename, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at mapped
    obtain ⟨id, h, rfl⟩ := mapped
    simp only [handle, handles.index inj h]
  | fresh i => cases mapped; simp only [handle, handles.length]

theorem AsmRef.ptrHandle_under (inj : R.Injective) (handles : AsmHandlesUnder R s.escaped t.escaped)
    (start : Nat) {a b} (mapped : renameOptional μ R a = some b) :
    ptrHandle μ start s a = ptrHandle μ start t b := by
  cases a with
  | none => cases mapped; rfl
  | some a =>
    change Option.map some (a.rename μ R) = some b at mapped
    obtain ⟨b, related, rfl⟩ := Option.map_eq_some_iff.mp mapped
    simp only [ptrHandle, handle_under μ inj handles start related]

/-- A list of renamed values resolves elementwise to the same external representation. -/
theorem asmMap_resolve {A B C : Type} {rename : A → Option B} {src : A → Option C}
    {dst : B → Option C} (agree : ∀ a b, rename a = some b → src a = dst b)
    {as : List A} {bs} (related : as.mapM rename = some bs) : as.mapM src = bs.mapM dst := by
  induction as generalizing bs with
  | nil => cases related; rfl
  | cons a rest ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at related
    obtain ⟨b, mapped, bs', tail, rfl⟩ := related
    simp only [List.mapM_cons, agree a b mapped, ih tail]

theorem AsmUnit.resolve_under (inj : R.Injective) (handles : AsmHandlesUnder R s.escaped t.escaped)
    (start : Nat) {a b} (mapped : rename μ R a = some b) :
    resolve μ start s a = resolve μ start t b := by
  cases a with
  | bits _ | poison => cases mapped; rfl
  | frag n ref off i =>
    obtain ⟨v, h, written⟩ := Option.bind_eq_some_iff.mp mapped
    cases written
    simp only [resolve, AsmRef.ptrHandle_under μ inj handles start h]

theorem AsmAction.resolve_under (inj : R.Injective) (handles : AsmHandlesUnder R s.escaped t.escaped)
    (start : Nat) {a b} (mapped : rename μ R a = some b) :
    resolve μ start s a = resolve μ start t b := by
  cases a with
  | alloc _ _ _ => cases mapped; rfl
  | free ref =>
    obtain ⟨v, h, done_⟩ := Option.bind_eq_some_iff.mp mapped
    cases done_
    simp only [resolve, AsmRef.handle_under μ inj handles start h]
  | store ref off units =>
    simp only [rename, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at mapped
    obtain ⟨v, h, vs, hs, rfl⟩ := mapped
    have same := asmMap_resolve (fun _ _ => AsmUnit.resolve_under μ inj handles start) hs
    simp only [resolve, AsmRef.handle_under μ inj handles start h, same]

theorem AsmValue.resolve_under (inj : R.Injective) (handles : AsmHandlesUnder R s.escaped t.escaped)
    (start : Nat) {a b} (mapped : rename μ R a = some b) :
    resolve μ start s a = resolve μ start t b := by
  obtain ⟨ty, v⟩ := a
  cases ty with
  | int _ | float _ _ => cases mapped; rfl
  | ptr n =>
    cases v with
    | poison => cases mapped; rfl
    | value pair =>
      obtain ⟨ref, off⟩ := pair
      obtain ⟨v, h, written⟩ := Option.bind_eq_some_iff.mp mapped
      cases written
      simp only [resolve, AsmRef.ptrHandle_under μ inj handles start h]

end Koan.Core
