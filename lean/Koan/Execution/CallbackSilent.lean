import Koan.Execution.CallbackFirst
import Koan.Execution.CallbackPace
import Koan.Execution.TraceChain
import Koan.Execution.CallBodySteps

/-!
# Moves of a callback run that show no step

When every op and response shows exactly its step (`OneStep`), a function that
returns shows one (`enter_ret_pos`), and a move that shows none is one of
three kinds (`CCfg.Move.silent`): a frame enters the callee that its first op
names; a frame asks the world to answer a call, whose next move shows the
call's step; or the world responds to a callback's return. So, after the
first, endless moves that show no step enter callees forever
(`CCfg.Move.silent_seq`), and the paths of ops that start such an endless
chain of calls show nothing (`program_silent`).
-/

namespace Koan.CallInteraction

open Memory

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  {A N : Type} [DecidableEq N] {w : N → Nat} [DialectDenote d (TraceM (Step A) (TraceState N w))]
  {respond : Respond d (TraceM (Step A) (TraceState N w))} {M : Module d}

/-- A program with callbacks that returns shows a step: its terminator's. -/
theorem program_ret_pos (hooks : HooksNoStep A (TraceState N w) d) (hone : OneStep respond)
    (n : Nat) :
    ∀ (f : Func d) env os (s : TraceState N w) vs k t s₁,
      (program respond M n f env os).run s (.ok (.ok (.ret (vs, k)), t, s₁)) → 0 < Step.ticks t := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro f env os s vs k t s₁ h
    match n, os, h with
    | 0, _, h =>
      rw [program, Func.runOps] at h
      cases (TraceM.run_except_pure _ _ _).1 h
    | n + 1, [], h =>
      rw [program, Func.runOps] at h
      cases (TraceM.run_liftExcept _ _ _).1 h
    | n + 1, o :: os, h =>
      have split : ∀ {e : CompletedEnd d (Step A) (TraceState N w)} {t' t₀ : List (Step A)},
          (.ok (.ok (.ret (vs, k)), t', s₁) : CompletedEnd d _ _) = e.after t₀ →
          ∃ t₁, e = .ok (.ok (.ret (vs, k)), t₁, s₁) ∧ t' = t₀ ++ t₁ := by
        intro e t' t₀ he
        rcases e with ⟨_, _⟩ | ⟨y, t₁, s'⟩
        · cases he
        simp only [TraceEnd.after, Except.ok.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        exact ⟨t₁, rfl, rfl⟩
      have hh := (head_iff respond (TraceEnd.notStuck_ok _ _ _)).1 h
      generalize hE : (Except.ok (Except.ok (Result.ret (vs, k)), t, s₁) :
        CompletedEnd d (Step A) (TraceState N w)) = E at hh
      cases hh with
      | exitUB => cases hE
      | tailFault => cases hE
      | denoteUB => cases hE
      | tailExhausted => cases hE
      | ret _ _ _ _ _ hx =>
        cases hE
        have := hone.exit _ _ _ _ hx
        simp only [TraceEnd.trace] at this
        omega
      | goto _ _ _ _ _ hx =>
        obtain ⟨t₁, rfl, rfl⟩ := split hE
        have := hone.exit _ _ _ _ hx
        simp only [TraceEnd.trace] at this
        rw [Step.ticks_append]
        omega
      | denote _ _ _ _ hx =>
        obtain ⟨t₁, rfl, rfl⟩ := split hE
        have := hone.denote _ _ _ _ hx
        simp only [TraceEnd.trace] at this
        rw [Step.ticks_append]
        omega
      | tail _ _ _ _ hc _ _ hen hx =>
        obtain ⟨t₁, rfl, rfl⟩ := split hE
        have := (hone.tails hc).1
        rcases Func.tailBody_ticks hooks hx with ⟨r, t', he, -⟩ | ⟨args', t₂, s₂, e₁, hr, ht₂, he⟩
        · cases he
        obtain ⟨t₃, rfl, rfl⟩ := split he
        have := ih _ (by omega) _ _ _ _ _ _ _ _ hr
        rw [Step.ticks_append, Step.ticks_append]
        omega
      | call _ _ _ _ hcall =>
        cases hcall with
        | fault => cases hE
        | exhausted => cases hE
        | @invoke sym ts vals j t₀ s' out hc hx =>
          obtain ⟨t₁, rfl, rfl⟩ := split hE
          have hj := (hone.calls hc).1
          rcases (TraceM.run_except_bind _ _ _ _).1 hx with
            ⟨a, t₂, s₂, e', -, hr, he⟩ | ⟨_, _, _, -, he⟩ | ⟨_, _, -, he⟩
          · obtain ⟨t₃, rfl, rfl⟩ := split he
            cases a with
            | fuelExhausted => cases (TraceM.run_except_pure _ _ _).1 hr
            | ret p =>
              obtain ⟨-, -, hp⟩ := resume_ret_inv (TraceEnd.notStuck_ok _ _ _) hr
              have := ih _ (by omega) _ _ _ _ _ _ _ _ hp
              rw [Step.ticks_append, Step.ticks_append]
              omega
          · cases he
          · cases he

/-- A function that is entered and returns shows a step, when the places of
a call show none. -/
theorem enter_ret_pos (hooks : HooksNoStep A (TraceState N w) d) (hone : OneStep respond) {n : Nat}
    {g : Func d} {vs ret : List (DVal d)} {k : Nat} {t : List (Step A)} {s s₁ : TraceState N w}
    (h : (enter respond M n g vs).run s (.ok (.ok (.ret (ret, k)), t, s₁))) : 0 < Step.ticks t := by
  obtain ⟨⟨_, _⟩, -, hb⟩ := (Func.callWith_traceRun (TraceEnd.notStuck_ok _ _ _)).1 h
  obtain ⟨_, _, _, _, _, hr, ht⟩ := Func.callBody_ret_ticks hooks hb
  rw [ht]
  exact program_ret_pos hooks hone n _ _ _ _ _ _ _ _ hr

/-- The ops of a frame. -/
def CCfg.ops : CCfg d N w → Option (List (Operation d))
  | .run _ _ os _ => some os
  | .wait .. | .framed .. => none

/-- A move that shows no step enters a callee named by its frame's first op,
asks the world to answer a call, whose next move shows the call's step, or
is the world's response to a callback's return. -/
theorem CCfg.Move.silent (hooks : HooksNoStep A (TraceState N w) d) (hone : OneStep respond) {c c₁ : CCfg d N w} {t : List (Step A)} {F : Nat}
    (h : CCfg.Move respond M c c₁ t F) (ht : Step.ticks t = 0) :
    (∃ os os₁, c.ops = some os ∧ c₁.ops = some os₁ ∧ M.callHead? os = some os₁) ∨
    (c₁.ops = none ∧ ∀ c₂ t₁ F₁, CCfg.Move respond M c₁ c₂ t₁ F₁ → 0 < Step.ticks t₁) ∨
    (c.ops = none ∧ ∃ os₁, c₁.ops = some os₁) := by
  cases h with
  | denote _ _ _ _ hx =>
    have := hone.denote _ _ _ _ hx
    simp only [TraceEnd.trace] at this
    omega
  | goto _ _ _ _ hx =>
    have := hone.exit _ _ _ _ hx
    simp only [TraceEnd.trace] at this
    omega
  | enter _ _ _ hc hg hen =>
    cases hc with
    | fixed hc => exact .inl ⟨_, _, rfl, rfl, Module.callHead?_call _ hc hg hen⟩
    | picked _ hs =>
      have := hone.pick _ _ _ _ _ hs
      simp only [TraceEnd.trace] at this
      rw [Step.ticks_append] at ht
      omega
  | tail _ _ _ _ hc hg _ hen =>
    cases hc with
    | fixed hc => exact .inl ⟨_, _, rfl, rfl, Module.callHead?_call _ hc hg hen⟩
    | picked _ hs =>
      have := hone.pick _ _ _ _ _ hs
      simp only [TraceEnd.trace] at this
      rw [Step.ticks_append] at ht
      omega
  | ret _ _ _ _ _ hx =>
    have := enter_ret_pos hooks hone hx
    rw [Step.ticks_append] at ht
    omega
  | request =>
    refine .inr (.inl ⟨rfl, fun c₂ t₁ F₁ h₁ => ?_⟩)
    cases h₁ with
    | finish hr => rw [hone.response hr]; exact Nat.one_pos
    | callback hr =>
      rw [Step.ticks_append, hone.response hr]
      exact Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_add_right _ _)
    | back hr =>
      rw [Step.ticks_append, hone.response hr]
      exact Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_add_right _ _)
  | frame =>
    refine .inr (.inl ⟨rfl, fun c₂ t₁ F₁ h₁ => ?_⟩)
    cases h₁ with
    | frameFinish hr =>
      rw [Step.ticks_append, hone.response hr]
      exact Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_add_right _ _)
    | frameCallback hr =>
      rw [Step.ticks_append, hone.response hr]
      exact Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_add_right _ _)
    | frameBack hr =>
      rw [Step.ticks_append, hone.response hr]
      exact Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_add_right _ _)
  | finish | frameFinish | callback | frameCallback => exact .inr (.inr ⟨rfl, _, rfl⟩)
  | back _ hx | frameBack _ hx =>
    have := enter_ret_pos hooks hone hx
    rw [Step.ticks_append] at ht
    omega

/-- After the first of them, endless moves that show no step each enter a
callee named by their frame's first op: an endless chain of calls. -/
theorem CCfg.Move.silent_seq (hooks : HooksNoStep A (TraceState N w) d) (hone : OneStep respond) {c : Nat → CCfg d N w}
    {t : Nat → List (Step A)} {F : Nat → Nat} (h : ∀ i, CCfg.Move respond M (c i) (c (i + 1)) (t i) (F i))
    (ht : ∀ i, Step.ticks (t i) = 0) :
    ∃ os : Nat → List (Operation d), ∀ i, (c (i + 1)).ops = some (os i) ∧ M.callHead? (os i) = some (os (i + 1)) := by
  have frame : ∀ i, ∃ os, (c (i + 1)).ops = some os := fun i => by
    rcases (h i).silent hooks hone (ht i) with ⟨_, os₁, -, h₁, -⟩ | ⟨-, hpos⟩ | ⟨-, hos⟩
    · exact ⟨os₁, h₁⟩
    · have := hpos _ _ _ (h (i + 1))
      have := ht (i + 1)
      omega
    · exact hos
  refine ⟨fun i => Classical.choose (frame i), fun i => ⟨Classical.choose_spec (frame i), ?_⟩⟩
  have h₀ := Classical.choose_spec (frame i)
  have h₁ := Classical.choose_spec (frame (i + 1))
  rcases (h (i + 1)).silent hooks hone (ht (i + 1)) with ⟨os, os₁, e₀, e₁, hh⟩ | ⟨e, -⟩ | ⟨e, -⟩
  · rw [h₀] at e₀
    rw [h₁] at e₁
    cases e₀
    cases e₁
    exact hh
  · rw [h₁] at e
    cases e
  · rw [h₀] at e
    cases e

/-- A path that is not stuck of ops that start no chain of calls, but an
endless one, shows nothing, when the places of a call show nothing: it runs
out of fuel, or hits UB where a call's places do. -/
theorem program_silent (hooks : HooksSilent (Step A) (TraceState N w) d) (n : Nat) :
    ∀ (f : Func d) (env : Env d) (os : List (Operation d)) (s : TraceState N w),
      (∀ c, ¬ M.CallChain os c) → ∀ e : CompletedEnd d (Step A) (TraceState N w),
      (program respond M n f env os).run s e → e.NotStuck →
        (∃ s', e = .ok (.ok .fuelExhausted, [], s')) ∨ ∃ r, e = .error (r, []) := by
  have hp := HooksSilent.places hooks
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro f env os s hno e he hne
    match n, os, he with
    | 0, _, he =>
      rw [program, Func.runOps] at he
      exact .inl ⟨s, (TraceM.run_except_pure _ _ _).1 he⟩
    | _ + 1, [], _ => exact absurd (Module.CallChain.stop rfl) (hno 0)
    | n + 1, o :: os, he =>
      have stop : M.callHead? (o :: os) = none → False := fun h => hno 0 (.stop h)
      cases (head_iff respond hne).1 he with
      | exitUB _ _ _ _ hc => exact (stop (Module.callHead?_noCallee os hc)).elim
      | ret _ _ _ _ hc => exact (stop (Module.callHead?_noCallee os hc)).elim
      | goto _ _ _ _ hc => exact (stop (Module.callHead?_noCallee os hc)).elim
      | denoteUB _ _ _ hc => exact (stop (Module.callHead?_noCallee os hc)).elim
      | denote _ _ _ hc => exact (stop (Module.callHead?_noCallee os hc)).elim
      | tailFault _ _ _ _ hc => exact (stop (Module.callHead?_picked os hc)).elim
      | tailExhausted _ _ _ _ hc => exact (stop (Module.callHead?_picked os hc)).elim
      | tail _ _ _ _ ht hg _ hen hx =>
        cases ht with
        | picked hc => exact (stop (Module.callHead?_picked os hc)).elim
        | fixed hc =>
          rcases Func.tailBody_iff.1 hx with ⟨r, t, he', rfl⟩ | ⟨args', t₁, s₁, e₃, he', hr, rfl⟩
          · have := hp.2.1 _ _ _ _ he'
            simp only [TraceEnd.trace] at this
            subst this
            exact .inr ⟨r, rfl⟩
          · have h₁ := hp.2.1 _ _ _ _ he'
            simp only [TraceEnd.trace] at h₁
            subst h₁
            rcases ih n (by omega) _ _ _ _
              (fun c hch => hno (c + 1) (.call (Module.callHead?_call os hc hg hen) hch)) _ hr
              (by rintro st t s₂ rfl; exact hne st t _ rfl) with ⟨s', rfl⟩ | ⟨r, rfl⟩
            · exact .inl ⟨_, rfl⟩
            · exact .inr ⟨r, rfl⟩
      | @call args _ _ _ _ _ _ hcall =>
        cases hcall with
        | fault hc => exact (stop (Module.callHead?_picked os hc)).elim
        | exhausted hc => exact (stop (Module.callHead?_picked os hc)).elim
        | @invoke sym ts vals j t₀ s' out hc hx =>
          cases hc with
          | picked hc => exact (stop (Module.callHead?_picked os hc)).elim
          | fixed hc =>
            have hout : out.NotStuck := by
              rintro st t s₂ rfl
              exact hne st _ _ rfl
            cases hg : M.func? sym with
            | none => exact (stop (Module.callHead?_noFunc os hc hg)).elim
            | some g =>
              rw [dispatch_func respond M hg] at hx
              have entered : ∀ {e₁ : CompletedEnd d (Step A) (TraceState N w)}, e₁.NotStuck →
                  (enter respond M n g args.toDVals).run s e₁ →
                  (∃ s', e₁ = .ok (.ok .fuelExhausted, [], s')) ∨ ∃ r, e₁ = .error (r, []) := by
                intro e₁ hne₁ h₁
                obtain ⟨body, genv, hen, hcp⟩ := (enter_iff respond hne₁).1 h₁
                have hno' : ∀ c, ¬ M.CallChain body c := fun c hch =>
                  hno (c + 1) (.call (Module.callHead?_call os hc hg hen) hch)
                cases hcp with
                | slotUB hs =>
                  have := hp.1 _ _ _ _ hs
                  simp only [TraceEnd.trace] at this
                  exact .inr ⟨_, by rw [this]⟩
                | enterUB hs he =>
                  have h₁ := hp.1 _ _ _ _ hs
                  have h₂ := hp.2.1 _ _ _ _ he
                  simp only [TraceEnd.trace] at h₁ h₂
                  exact .inr ⟨_, by rw [h₁, h₂]; rfl⟩
                | body hs he hr hne₂ =>
                  have h₁ := hp.1 _ _ _ _ hs
                  have h₂ := hp.2.1 _ _ _ _ he
                  simp only [TraceEnd.trace] at h₁ h₂
                  subst h₁ h₂
                  rename_i e₂
                  have hns : e₂.NotStuck := by
                    rintro st t s₂ rfl
                    exact hne₁ st t _ rfl
                  rcases ih n (by omega) g _ body _ hno' e₂ hr hns with ⟨s', rfl⟩ | ⟨r, rfl⟩
                  · exact .inl ⟨_, rfl⟩
                  · exact .inr ⟨r, rfl⟩
                | leaveUB hs he hr =>
                  rcases ih n (by omega) g _ body _ hno' _ hr (TraceEnd.notStuck_ok _ _ _) with
                    ⟨s', h⟩ | ⟨r, h⟩ <;> cases h
                | ret hs he hr =>
                  rcases ih n (by omega) g _ body _ hno' _ hr (TraceEnd.notStuck_ok _ _ _) with
                    ⟨s', h⟩ | ⟨r, h⟩ <;> cases h
              rcases (TraceM.run_except_bind _ _ _ _).1 hx with
                ⟨a, t, s₂, e', hen, hr, rfl⟩ | ⟨er, t, s₂, -, rfl⟩ | ⟨r, t, hen, rfl⟩
              · rcases entered (TraceEnd.notStuck_ok _ _ _) hen with ⟨s₃, h₃⟩ | ⟨_, h₃⟩
                · cases h₃
                  cases (TraceM.run_except_pure _ _ _).1 hr
                  exact .inl ⟨_, rfl⟩
                · cases h₃
              · exact absurd rfl (hout _ _ _)
              · rcases entered (TraceEnd.notStuck_error _ _) hen with ⟨_, h₃⟩ | ⟨_, h₃⟩
                · cases h₃
                · cases h₃
                  exact .inr ⟨_, rfl⟩

end Koan.CallInteraction
