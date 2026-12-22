import Koan.Execution.TraceFinite
import Koan.Execution.TraceCallPath
import Koan.Execution.CallRelation
import Koan.Execution.TraceHooksSilent

/-!
# The places of a call show no step

In the traced layer of marked traces, each op, external call and rule that
picks a callee shows one step (`OpsOneStep`), and the fuel of a run is
counted in those steps. What a call does at the places of its callee's
signature (#53) is not an op: in `DialectTrace.stepAt` it shows its acts
and no step (`DialectTrace.stepAt_hooksNoStep`). `HooksNoStep` states that
for any semantics, and with it a traced call shows the steps of its
callee's ops and no other (`Func.traceCall_ret_ticks`,
`Func.TCallPath.ticks`), as a tail call shows its callee's
(`Func.traceTail_ticks`). The theorems that count the steps of a run use
it where they once took the default hooks.
-/

namespace Koan

open Memory

variable {A σ α : Type}

/-- Every path of the computation `x`, from every state, shows no step. -/
def NoStep (x : TraceM (Step A) σ α) : Prop := ∀ s e, x s e → Step.ticks e.trace = 0

/-- A computation that shows no step relates to anything: `pure` shows none,
and a sequence of two that show none shows none. -/
theorem NoStep.bindRelation :
    BindRelation (m := TraceM (Step A) σ) (n := TraceM (Step A) σ) fun x _ => NoStep x where
  pure a := fun s e h => by
    have h : e = .ok (a, [], s) := h
    subst h
    rfl
  bind {α β} {x _ f _} hx hf := fun s e h => by
    rcases (TraceM.bind_apply _ _ _ _).1 h with ⟨a, t, s', e', h₁, h₂, rfl⟩ | ⟨r, t, h₁, rfl⟩
    · have h₁' := hx _ _ h₁
      rw [TraceEnd.trace_after, Step.ticks_append, hf a _ _ h₂]
      simpa [TraceEnd.trace] using h₁'
    · simpa [TraceEnd.trace] using hx _ _ h₁

variable (A σ) in
/-- What a call does at each place of a signature shows no step, on any
path, from any state. -/
abbrev HooksNoStep (d : Dialect) [TyDenote d.Ty] [DialectSignature d]
    [DialectDenote d (TraceM (Step A) σ)] : Prop :=
  HooksRelated d (m := TraceM (Step A) σ) (n := TraceM (Step A) σ) fun x _ => NoStep x

variable {d : Dialect} [TyDenote d.Ty] [DialectSignature d]

/-- The default hooks show no step. -/
theorem HooksNoStep.of_default [DialectDenote d (TraceM (Step A) σ)]
    (h : HooksDefault d (TraceM (Step A) σ)) : HooksNoStep A σ d :=
  HooksRelated.of_default NoStep.bindRelation h h

/-- A computation that shows nothing shows no step. -/
theorem Silent.noStep {x : TraceM (Step A) σ α} (h : Silent x) : NoStep x := fun s e he => by
  rw [h s e he]
  rfl

/-- Places that show nothing show no step. -/
theorem HooksSilent.noStep [DialectDenote d (TraceM (Step A) σ)] (h : HooksSilent (Step A) σ d) :
    HooksNoStep A σ d :=
  ⟨fun as t => (h.resultSlot as t).noStep, fun as t x => (h.enterArg as t x).noStep,
    fun as t slot x => (h.leaveResult as t slot x).noStep⟩

/-- A computation of the traced layer, each act an act of the marked trace,
shows no step. -/
theorem NoStep.mapActs {B : Type} (x : TraceM B σ α) :
    NoStep (TraceM.mapActs (fun a => [Step.act a]) x) := fun _ _ h => by
  obtain ⟨e', -, rfl⟩ := h
  have h0 : ∀ l : List B, Step.ticks (l.flatMap fun a => [Step.act a]) = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => simpa [Step.ticks] using ih
  rw [TraceEnd.trace_mapActs]
  exact h0 _

section

variable [DialectEffects d] {N : Type} [DecidableEq N] (lay : N → MemLayout)
  (ρ : DialectEffects.Mem d → N) (L : RunItems)

/-- In the traced layer of marked traces, each place of a call shows its
acts and no step. -/
theorem DialectTrace.stepAt_hooksNoStep [DialectTrace d] :
    letI := DialectTrace.stepAt (d := d) lay ρ L
    HooksNoStep (DialectTrace.Acts d) (TraceState N (unitsOf lay)) d :=
  letI := DialectTrace.stepAt (d := d) lay ρ L
  ⟨fun _ _ => NoStep.mapActs _, fun _ _ _ => NoStep.mapActs _, fun _ _ _ _ => NoStep.mapActs _⟩

end

variable {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem] [DecidableEq d.Ty]
  [DialectCall d] [DialectDenote d (TraceM (Step A) (TraceState Mem unit))]
  [DialectExtCall d (TraceM (Step A) (TraceState Mem unit))]

omit [DecidableEq Mem] [DialectCall d] [DialectExtCall d (TraceM (Step A) (TraceState Mem unit))] in
/-- The places of a whole signature show no step, when each does. -/
theorem HooksNoStep.places (h : HooksNoStep A (TraceState Mem unit) d) :
    (∀ (ass : List (List Attr)) (ts : List d.Ty),
      NoStep (resultSlots (m := TraceM (Step A) (TraceState Mem unit)) ass ts)) ∧
    (∀ (ass : List (List Attr)) (vs : List (DVal d)),
      NoStep (enterArgs (m := TraceM (Step A) (TraceState Mem unit)) ass vs)) ∧
    ∀ (ass : List (List Attr)) (slots : List (Option (DVal d))) (vs : List (DVal d)), NoStep (leaveResults (m := TraceM (Step A) (TraceState Mem unit)) ass slots vs) :=
  ⟨fun ass ts => h.resultSlots NoStep.bindRelation ass ts,
    fun ass vs => h.enterArgs NoStep.bindRelation ass vs,
    fun ass slots vs => h.leaveResults NoStep.bindRelation ass slots vs⟩

variable {M : Module d} {n : Nat} {g : Func d} {args : List (DVal d)} {body : List (Operation d)}
  {s : TraceState Mem unit}

/-- A traced call that returns, when the places show no step: its callee's
ops return the same steps left, from the traced state after the slots and
the arguments, with a marked trace of as many steps as the call's. -/
theorem Func.traceCall_ret_ticks (hooks : HooksNoStep A (TraceState Mem unit) d)
    {ws : List (DVal d)} {k : Nat} {t : List (Step A)} {s' : TraceState Mem unit}
    (h : Func.traceCall (Step A) M n g args body s (.ok (.ok (.ret (ws, k)), t, s'))) :
    ∃ (args' : List (DVal d)) (s₂ : TraceState Mem unit) (vs : List (DVal d)) (t₃ : List (Step A))
      (s₃ : TraceState Mem unit), Func.traceOps (Step A) M n g (g.bindParams args') body s₂
      (.ok (.ok (.ret (vs, k)), t₃, s₃)) ∧ Step.ticks t = Step.ticks t₃ := by
  have hp := HooksNoStep.places hooks
  have hc := Func.traceCall_iff.1 h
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

/-- Each way a traced call ends, when the places show no step, shows as many
steps as the end of its callee's ops, or none when it ends in UB at a
place before them. -/
theorem Func.TCallPath.ticks (hooks : HooksNoStep A (TraceState Mem unit) d)
    {e : TraceEnd (Step A) (TraceState Mem unit) (Except Stuck (Result (List (DVal d) × Nat)))}
    (h : Func.TCallPath M n g args body s e) :
    Step.ticks e.trace = 0 ∨ ∃ (args' : List (DVal d)) (s₂ : TraceState Mem unit)
      (e₁ : TraceEnd (Step A) (TraceState Mem unit) (Except Stuck (Result (List (DVal d) × Nat)))),
      Func.traceOps (Step A) M n g (g.bindParams args') body s₂ e₁ ∧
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

/-- A traced tail call, when the places show no step: its callee's ops
end as it does, from the traced state after the arguments, after a trace
of no step; or it ends in UB where the callee receives them, with no
step. -/
theorem Func.traceTail_ticks (hooks : HooksNoStep A (TraceState Mem unit) d)
    {e : TraceEnd (Step A) (TraceState Mem unit) (Except Stuck (Result (List (DVal d) × Nat)))}
    (h : Func.traceTail (Step A) M n g args body s e) :
    (∃ r t, e = .error (r, t) ∧ Step.ticks t = 0) ∨
      ∃ (args' : List (DVal d)) (t₁ : List (Step A)) (s₁ : TraceState Mem unit)
        (e₁ : TraceEnd (Step A) (TraceState Mem unit) (Except Stuck (Result (List (DVal d) × Nat)))),
        Func.traceOps (Step A) M n g (g.bindParams args') body s₁ e₁ ∧
        Step.ticks t₁ = 0 ∧ e = e₁.after t₁ := by
  have hp := HooksNoStep.places hooks
  rcases Func.traceTail_iff.1 h with ⟨r, t, he, rfl⟩ | ⟨args', t₁, s₁, e₁, he, hr, rfl⟩
  · exact .inl ⟨r, t, rfl, by simpa [TraceEnd.trace] using hp.2.1 _ _ _ _ he⟩
  · exact .inr ⟨args', t₁, s₁, e₁, hr, by simpa [TraceEnd.trace] using hp.2.1 _ _ _ _ he, rfl⟩

end Koan
