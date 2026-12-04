import Koan.Core.AsmFinishRenaming

/-! # Replaying assembly answers across allocation numberings

Observable replies already use public handle ordinals. Private oracle replies
rename their references to entry allocations, while fresh references retain
their index among the current reply's own allocations.
-/

namespace Koan.Core

open Memory

variable {N : Type} [DecidableEq N] {w : N → Nat} (μ : Nat → N) {R : Renaming N}
    {s t : TraceState N w}

/-- The public answer uses the same actions, in the same order. -/
theorem answerAsm_under {b rs xs ys sv tv vs target reply}
    (args : xs.mapM (asmRenameValue μ R) = some ys)
    (initial : AsmStateUnder μ R s t) (cap : AsmCapabilitiesUnder μ R b.decl.effects sv tv)
    (done_ : answerAsm μ b rs ys t tv reply = some (vs,target)) :
    ∃ src source, answerAsm μ b rs xs s sv reply = some (src,source) ∧
      src.mapM (asmRenameValue μ R) = some vs ∧ AsmStateUnder μ R source target := by
  simp only [answerAsm, Option.bind_eq_bind, Option.bind_eq_some_iff] at done_ ⊢
  obtain ⟨ta, actions, finished⟩ := done_
  obtain ⟨sa, replay, after⟩ := cap reply.2 ta actions
  obtain ⟨values, source, finish, mapped, related⟩ :=
    finishAsm_under μ args initial (cap.state μ).handles after finished
  exact ⟨values, source, ⟨sa, replay, finish⟩, mapped, related⟩

/-- Each keyed action resolves to exactly the public primitive whose
capability was matched. The relation is retained for the remaining actions. -/
theorem keyedActions_under (inj : R.Injective) (e : Effects Nat) (start : Nat)
    {as bs : List AsmAction} (paired : as.mapM (AsmAction.rename μ R) = some bs)
    (cap : AsmCapabilitiesUnder μ R e s t) {target}
    (acted : bs.foldlM (fun st a => (a.resolve μ start st).bind (applyAsmAction μ e st)) t = some target) :
    ∃ source, as.foldlM (fun st a => (a.resolve μ start st).bind (applyAsmAction μ e st)) s = some source ∧
      AsmStateUnder μ R source target := by
  induction as generalizing s t bs with
  | nil =>
    cases paired
    cases acted
    exact ⟨s, rfl, cap.state μ⟩
  | cons a rest ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at paired
    obtain ⟨b, mapped, bs', paired, rfl⟩ := paired
    rw [List.foldlM_cons] at acted ⊢
    obtain ⟨mid, ran, restDone⟩ := Option.bind_eq_some_iff.mp acted
    obtain ⟨action, resolved, done_⟩ := Option.bind_eq_some_iff.mp ran
    have same := AsmAction.resolve_under μ inj (cap.state μ).handles start mapped
    obtain ⟨smid, replay, cont⟩ := cap.step μ done_
    obtain ⟨source, result, related⟩ := ih paired cont restDone
    exact ⟨source, by simp [same, resolved, replay, result], related⟩

theorem answerPureAsm_under (inj : R.Injective) {b rs xs ys sv tv vs target srcAns dstAns}
    (args : xs.mapM (asmRenameValue μ R) = some ys)
    (initial : AsmStateUnder μ R s t) (cap : AsmCapabilitiesUnder μ R b.decl.effects sv tv)
    (paired : AsmAnswer.rename μ R srcAns = some dstAns)
    (done_ : answerPureAsm μ b rs ys t tv dstAns = some (vs,target)) :
    ∃ src source, answerPureAsm μ b rs xs s sv srcAns = some (src,source) ∧
      src.mapM (asmRenameValue μ R) = some vs ∧ AsmStateUnder μ R source target := by
  simp only [AsmAnswer.rename, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at paired
  obtain ⟨values, mapped, actions, paired, rfl⟩ := paired
  simp only [answerPureAsm, Option.bind_eq_bind, Option.bind_eq_some_iff] at done_ ⊢
  obtain ⟨ta, acted, reply, resolved, finish⟩ := done_
  obtain ⟨sa, replay, after⟩ := keyedActions_under μ inj _ _ paired cap acted
  have same := asmMap_resolve (fun _ _ => AsmValue.resolve_under μ inj after.handles tv.escaped.length) mapped
  obtain ⟨vs, before, finished, renamed, related⟩ :=
    finishAsm_under μ args initial (cap.state μ).handles after finish
  rw [(cap.state μ).handles.length]
  exact ⟨vs, before, ⟨sa, replay, reply, same.trans resolved, finished⟩, renamed, related⟩

end Koan.Core
