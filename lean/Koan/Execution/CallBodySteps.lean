import Koan.Execution.CallBodyPaths

/-!
# The steps a call's body shows, whatever runs its ops

When the places of a call show no step (`HooksNoStep`), a call shows the
steps of its callee's ops and no more, as `Func.traceCall_ret_ticks`,
`Func.TCallPath.ticks` and `Func.traceTail_ticks`
(`Koan.Execution.TraceHookSteps`) say of the traced interpreter. Nothing in
that count reads how the ops run, so it holds of any run of them
(`Func.callBody_ret_ticks`, `Func.CallPath.ticks`, `Func.tailBody_ticks`),
such as a run with callbacks.
-/

namespace Koan

open Memory

variable {A : Type} {d : Dialect} [TyDenote d.Ty] [DialectSignature d]
  {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem] [DecidableEq d.Ty]
  [DialectDenote d (TraceM (Step A) (TraceState Mem unit))]
  {run : Func d → Env d → List (Operation d) → ExceptT Stuck (TraceM (Step A) (TraceState Mem unit)) (Result (List (DVal d) × Nat))}
  {g : Func d} {args : List (DVal d)} {body : List (Operation d)} {s : TraceState Mem unit}

/-- A call's body that returns, when the places show no step: its callee's
ops return the same steps left, from the traced state after the slots and
the arguments, with a marked trace of as many steps as the call's. -/
theorem Func.callBody_ret_ticks (hooks : HooksNoStep A (TraceState Mem unit) d)
    {ws : List (DVal d)} {k : Nat} {t : List (Step A)} {s' : TraceState Mem unit}
    (h : (Func.callBody run g args body).run s (.ok (.ok (.ret (ws, k)), t, s'))) :
    ∃ (args' : List (DVal d)) (s₂ : TraceState Mem unit) (vs : List (DVal d)) (t₃ : List (Step A))
      (s₃ : TraceState Mem unit), (run g (g.bindParams args') body).run s₂
      (.ok (.ok (.ret (vs, k)), t₃, s₃)) ∧ Step.ticks t = Step.ticks t₃ := by
  have hp := HooksNoStep.places hooks
  have hc := Func.callBody_iff.1 h
  generalize hE : (Except.ok (Except.ok (Result.ret (ws, k)), t, s') :
    TraceEnd (Step A) (TraceState Mem unit) (Except Stuck (Result (List (DVal d) × Nat)))) = E at hc
  cases hc with
  | slotUB => cases hE
  | enterUB => cases hE
  | leaveUB => cases hE
  | body hs he hr hne =>
    rename_i e₁
    rcases e₁ with ⟨_, _⟩ | ⟨y, t₃, s₃⟩
    · simp [TraceEnd.after, Except.map] at hE
    · simp only [TraceEnd.after, Except.map, Except.ok.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, -, -⟩ := hE
      exact absurd rfl (hne _ _ _)
  | ret hs he hr hl =>
    simp only [Except.ok.injEq, Prod.mk.injEq, Result.ret.injEq] at hE
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := hE
    refine ⟨_, _, _, _, _, hr, ?_⟩
    have h₁ := hp.1 _ _ _ _ hs
    have h₂ := hp.2.1 _ _ _ _ he
    have h₄ := hp.2.2 _ _ _ _ _ hl
    simp only [TraceEnd.trace] at h₁ h₂ h₄
    simp only [Step.ticks_append, h₁, h₂, h₄]
    omega

/-- Each way a call ends, when the places show no step, shows as many
steps as the end of its callee's ops, or none when it ends in UB at a
place before them. -/
theorem Func.CallPath.ticks (hooks : HooksNoStep A (TraceState Mem unit) d)
    {e : TraceEnd (Step A) (TraceState Mem unit) (Except Stuck (Result (List (DVal d) × Nat)))}
    (h : Func.CallPath run g args body s e) :
    Step.ticks e.trace = 0 ∨ ∃ (args' : List (DVal d)) (s₂ : TraceState Mem unit)
      (e₁ : TraceEnd (Step A) (TraceState Mem unit) (Except Stuck (Result (List (DVal d) × Nat)))),
      (run g (g.bindParams args') body).run s₂ e₁ ∧
      Step.ticks e.trace = Step.ticks e₁.trace := by
  have hp := HooksNoStep.places hooks
  cases h with
  | slotUB hs => exact .inl (by simpa [TraceEnd.trace] using hp.1 _ _ _ _ hs)
  | enterUB hs he =>
    refine .inl ?_
    have h₁ := hp.1 _ _ _ _ hs
    have h₂ := hp.2.1 _ _ _ _ he
    simp only [TraceEnd.trace] at h₁ h₂ ⊢
    simp only [Step.ticks_append, h₁, h₂]
  | body hs he hr hne =>
    refine .inr ⟨_, _, _, hr, ?_⟩
    have h₁ := hp.1 _ _ _ _ hs
    have h₂ := hp.2.1 _ _ _ _ he
    simp only [TraceEnd.trace] at h₁ h₂
    rename_i e₁
    rcases e₁ with ⟨_, _⟩ | ⟨_, _, _⟩ <;>
      simp [TraceEnd.after, Except.map, TraceEnd.trace, Step.ticks_append, h₁, h₂]
  | leaveUB hs he hr hl =>
    refine .inr ⟨_, _, _, hr, ?_⟩
    have h₁ := hp.1 _ _ _ _ hs
    have h₂ := hp.2.1 _ _ _ _ he
    have h₄ := hp.2.2 _ _ _ _ _ hl
    simp only [TraceEnd.trace] at h₁ h₂ h₄ ⊢
    simp only [Step.ticks_append, h₁, h₂, h₄]
    omega
  | ret hs he hr hl =>
    refine .inr ⟨_, _, _, hr, ?_⟩
    have h₁ := hp.1 _ _ _ _ hs
    have h₂ := hp.2.1 _ _ _ _ he
    have h₄ := hp.2.2 _ _ _ _ _ hl
    simp only [TraceEnd.trace] at h₁ h₂ h₄ ⊢
    simp only [Step.ticks_append, h₁, h₂, h₄]
    omega

/-- A tail call's body, when the places show no step: its callee's ops
end as it does, from the traced state after the arguments, after a trace
of no step; or it ends in UB where the callee receives them, with no
step. -/
theorem Func.tailBody_ticks (hooks : HooksNoStep A (TraceState Mem unit) d)
    {e : TraceEnd (Step A) (TraceState Mem unit) (Except Stuck (Result (List (DVal d) × Nat)))}
    (h : (Func.tailBody run g args body).run s e) :
    (∃ r t, e = .error (r, t) ∧ Step.ticks t = 0) ∨
      ∃ (args' : List (DVal d)) (t₁ : List (Step A)) (s₁ : TraceState Mem unit)
        (e₁ : TraceEnd (Step A) (TraceState Mem unit) (Except Stuck (Result (List (DVal d) × Nat)))),
        (run g (g.bindParams args') body).run s₁ e₁ ∧
        Step.ticks t₁ = 0 ∧ e = e₁.after t₁ := by
  have hp := HooksNoStep.places hooks
  rcases Func.tailBody_iff.1 h with ⟨r, t, he, rfl⟩ | ⟨args', t₁, s₁, e₁, he, hr, rfl⟩
  · exact .inl ⟨r, t, rfl, by simpa [TraceEnd.trace] using hp.2.1 _ _ _ _ he⟩
  · exact .inr ⟨args', t₁, s₁, e₁, hr, by simpa [TraceEnd.trace] using hp.2.1 _ _ _ _ he, rfl⟩

end Koan
