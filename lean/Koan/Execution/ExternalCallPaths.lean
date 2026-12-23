import Koan.Execution.CallBodyPaths
import Koan.Execution.ExternalCallPlaces

/-!
# A marked external call, one place at a time

A call to a marked external declaration does what `Func.extCallAwait` says
around the world's rule: each result gets its slot; a frame is entered; the
declaration receives its arguments; the world is handed the results' slots
and those arguments and asked for the results whose slots are none; and on
each answer of those types the call gives its results, given their slots,
and the frame is left. `Func.ExtCallPath` names each way such a call ends,
whatever runs the world's rule (`Func.extCallAwait_iff`), as
`Func.CallPath` does for a call of a function of the module. The theorems
that follow a run through the world's callbacks read a marked declaration
through it (#353).
-/

namespace Koan

open Memory

section

variable {B : Type} {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem]
  {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d]
  [DialectDenote d (TraceM B (TraceState Mem unit))]

/-- The world's rule at a marked declaration, as an external call runs it:
the rule of the traced layer for the declaration `e`, the module `M`, the
parameter types `ts`, the budget `n` and the callbacks' entry `enter`. -/
abbrev ExtRule (d : Dialect) [TyDenote d.Ty] (B Mem : Type) (unit : Mem → Nat) :=
  Module d → Name → List d.Ty → List (DVal d) → List d.Ty → (fuel : Nat) →
    ((k : Nat) → k ≤ fuel → Func d → List (DVal d) → BodyResult d (TraceM B (TraceState Mem unit))) →
    BodyResult d (TraceM B (TraceState Mem unit))

/-- The ways a call of the marked declaration `e`, with the result types
`rs`, the parameter types `ts`, the arguments `args`, the budget `n` and the
callbacks' entry `enter`, whose world's rule is `apply`, ends from the
traced state `s`: UB where a result gets its slot, where the declaration
receives its arguments, or where the call gives its results; any other end
of the world's rule, which is the call's, with the frame left; an answer of
types other than those the call asks for, which is stuck, with the frame
left; or an answer whose results the call gives, with the frame left. -/
inductive Func.ExtCallPath (apply : ExtRule d B Mem unit) (M : Module d) (e : Extern d)
    (rs ts : List d.Ty) (args : List (DVal d)) (n : Nat)
    (enter : (k : Nat) → k ≤ n → Func d → List (DVal d) →
      BodyResult d (TraceM B (TraceState Mem unit))) (s : TraceState Mem unit) :
    TraceEnd B (TraceState Mem unit) (Except Stuck (Result (List (DVal d) × Nat))) → Prop
  | slotUB {r : String} {t : List B} :
      resultSlots (m := TraceM B (TraceState Mem unit)) (padAttrs rs.length e.resultAttrs) rs s
        (.error (r, t)) →
      Func.ExtCallPath apply M e rs ts args n enter s (.error (r, t))
  | enterUB {slots : List (Option (DVal d))} {t₁ : List B} {s₁ : TraceState Mem unit} {r : String}
      {t : List B} :
      resultSlots (m := TraceM B (TraceState Mem unit)) (padAttrs rs.length e.resultAttrs) rs s
        (.ok (slots, t₁, s₁)) →
      enterArgs (m := TraceM B (TraceState Mem unit)) (Func.paramAttrsAll e.func) args
        { s₁ with mem := s₁.mem.enter } (.error (r, t)) →
      Func.ExtCallPath apply M e rs ts args n enter s (.error (r, t₁ ++ t))
  | answer {slots : List (Option (DVal d))} {t₁ : List B} {s₁ : TraceState Mem unit}
      {args' : List (DVal d)} {t₂ : List B} {s₂ : TraceState Mem unit}
      {e' : TraceEnd B (TraceState Mem unit) (Except Stuck (Result (List (DVal d) × Nat)))} :
      resultSlots (m := TraceM B (TraceState Mem unit)) (padAttrs rs.length e.resultAttrs) rs s
        (.ok (slots, t₁, s₁)) →
      enterArgs (m := TraceM B (TraceState Mem unit)) (Func.paramAttrsAll e.func) args
        { s₁ with mem := s₁.mem.enter } (.ok (args', t₂, s₂)) →
      (apply M e.name ts (hiddenSlots slots ++ args') (requestedResults rs slots) n enter).run s₂ e' →
      (∀ p t s', e' ≠ .ok (.ok (.ret p), t, s')) →
      Func.ExtCallPath apply M e rs ts args n enter s
        (TraceEnd.after t₁ ((e'.after t₂).map fun r =>
          (r.1, r.2.1, ({ r.2.2 with mem := r.2.2.mem.exit } : TraceState Mem unit))))
  | mistyped {slots : List (Option (DVal d))} {t₁ : List B} {s₁ : TraceState Mem unit}
      {args' : List (DVal d)} {t₂ : List B} {s₂ : TraceState Mem unit} {vs : List (DVal d)}
      {k : Nat} {t₃ : List B} {s₃ : TraceState Mem unit} :
      resultSlots (m := TraceM B (TraceState Mem unit)) (padAttrs rs.length e.resultAttrs) rs s
        (.ok (slots, t₁, s₁)) →
      enterArgs (m := TraceM B (TraceState Mem unit)) (Func.paramAttrsAll e.func) args
        { s₁ with mem := s₁.mem.enter } (.ok (args', t₂, s₂)) →
      (apply M e.name ts (hiddenSlots slots ++ args') (requestedResults rs slots) n enter).run s₂
        (.ok (.ok (.ret (vs, k)), t₃, s₃)) →
      vs.map (·.1) ≠ requestedResults rs slots →
      Func.ExtCallPath apply M e rs ts args n enter s
        (.ok (stuck s!"@{e.name} gives values of types other than its call's result types",
          t₁ ++ (t₂ ++ t₃), { s₃ with mem := s₃.mem.exit }))
  | leaveUB {slots : List (Option (DVal d))} {t₁ : List B} {s₁ : TraceState Mem unit}
      {args' : List (DVal d)} {t₂ : List B} {s₂ : TraceState Mem unit} {vs : List (DVal d)}
      {k : Nat} {t₃ : List B} {s₃ : TraceState Mem unit} {r : String} {t : List B} :
      resultSlots (m := TraceM B (TraceState Mem unit)) (padAttrs rs.length e.resultAttrs) rs s
        (.ok (slots, t₁, s₁)) →
      enterArgs (m := TraceM B (TraceState Mem unit)) (Func.paramAttrsAll e.func) args
        { s₁ with mem := s₁.mem.enter } (.ok (args', t₂, s₂)) →
      (apply M e.name ts (hiddenSlots slots ++ args') (requestedResults rs slots) n enter).run s₂
        (.ok (.ok (.ret (vs, k)), t₃, s₃)) →
      vs.map (·.1) = requestedResults rs slots →
      leaveResults (m := TraceM B (TraceState Mem unit)) (padAttrs rs.length e.resultAttrs) slots
        (fillSlots slots vs) s₃ (.error (r, t)) →
      Func.ExtCallPath apply M e rs ts args n enter s (.error (r, t₁ ++ (t₂ ++ (t₃ ++ t))))
  | ret {slots : List (Option (DVal d))} {t₁ : List B} {s₁ : TraceState Mem unit}
      {args' : List (DVal d)} {t₂ : List B} {s₂ : TraceState Mem unit} {vs : List (DVal d)}
      {k : Nat} {t₃ : List B} {s₃ : TraceState Mem unit} {ws : List (DVal d)} {t₄ : List B}
      {s₄ : TraceState Mem unit} :
      resultSlots (m := TraceM B (TraceState Mem unit)) (padAttrs rs.length e.resultAttrs) rs s
        (.ok (slots, t₁, s₁)) →
      enterArgs (m := TraceM B (TraceState Mem unit)) (Func.paramAttrsAll e.func) args
        { s₁ with mem := s₁.mem.enter } (.ok (args', t₂, s₂)) →
      (apply M e.name ts (hiddenSlots slots ++ args') (requestedResults rs slots) n enter).run s₂
        (.ok (.ok (.ret (vs, k)), t₃, s₃)) →
      vs.map (·.1) = requestedResults rs slots →
      leaveResults (m := TraceM B (TraceState Mem unit)) (padAttrs rs.length e.resultAttrs) slots
        (fillSlots slots vs) s₃ (.ok (ws, t₄, s₄)) →
      Func.ExtCallPath apply M e rs ts args n enter s
        (.ok (.ok (.ret (ws, k)), t₁ ++ (t₂ ++ (t₃ ++ t₄)), { s₄ with mem := s₄.mem.exit }))

variable {apply : ExtRule d B Mem unit} {M : Module d} {e : Extern d} {rs ts : List d.Ty}
  {args : List (DVal d)} {n : Nat}
  {enter : (k : Nat) → k ≤ n → Func d → List (DVal d) → BodyResult d (TraceM B (TraceState Mem unit))}
  {s : TraceState Mem unit}

/-- The paths of a call to a marked declaration are its ways to end. -/
theorem Func.extCallAwait_iff (hm : e.marked = true)
    {E : TraceEnd B (TraceState Mem unit) (Except Stuck (Result (List (DVal d) × Nat)))} :
    (Func.extCallAwait M apply e rs ts args n enter).run s E ↔
      Func.ExtCallPath apply M e rs ts args n enter s E := by
  simp only [Func.extCallAwait, hm, ite_true]
  rw [TraceM.run_lift_bind]
  constructor
  · rintro (⟨slots, t₁, s₁, e', hs, h, rfl⟩ | ⟨r, t, hs, rfl⟩)
    · obtain ⟨e'', hin, rfl⟩ := (TraceM.run_inFrame _ _ _).1 h
      rcases (TraceM.run_lift_bind _ _ _ _).1 hin with ⟨args', t₂, s₂, e₃, he, hb, rfl⟩ |
        ⟨r, t, he, rfl⟩
      · rcases (TraceM.run_except_bind _ _ _ _).1 hb with ⟨a, t₃, s₃, e₄, ha, hp, rfl⟩ |
          ⟨er, t₃, s₃, ha, rfl⟩ | ⟨r, t₃, ha, rfl⟩
        · cases a with
          | fuelExhausted =>
            cases (TraceM.run_except_pure _ _ _).1 hp
            have := Func.ExtCallPath.answer (apply := apply) (enter := enter) hs he ha
              (fun _ _ _ h => nomatch h)
            simpa [TraceEnd.after, Except.map] using this
          | ret p =>
            obtain ⟨vs, k⟩ := p
            dsimp only at hp
            by_cases hty : vs.map (·.1) = requestedResults rs slots
            · simp only [hty, ↓reduceIte] at hp
              rw [TraceM.run_lift_bind] at hp
              rcases hp with ⟨ws, t₄, s₄, e₅, hl, hpure, rfl⟩ | ⟨r, t, hl, rfl⟩
              · cases (TraceM.run_except_pure _ _ _).1 hpure
                have := Func.ExtCallPath.ret (apply := apply) (enter := enter) hs he ha hty hl
                simpa [TraceEnd.after, Except.map, List.append_assoc] using this
              · have := Func.ExtCallPath.leaveUB (apply := apply) (enter := enter) hs he ha hty hl
                simpa [TraceEnd.after, Except.map, List.append_assoc] using this
            · simp only [hty, ↓reduceIte] at hp
              cases (TraceM.run_liftExcept _ _ _).1 hp
              have := Func.ExtCallPath.mistyped (apply := apply) (enter := enter) hs he ha hty
              simpa [TraceEnd.after, Except.map, List.append_assoc, stuck] using this
        · have := Func.ExtCallPath.answer (apply := apply) (enter := enter) hs he ha
            (fun _ _ _ h => nomatch h)
          simpa [TraceEnd.after, Except.map] using this
        · have := Func.ExtCallPath.answer (apply := apply) (enter := enter) hs he ha
            (fun _ _ _ h => nomatch h)
          simpa [TraceEnd.after, Except.map] using this
      · exact .enterUB hs he
    · exact .slotUB hs
  · intro h
    cases h with
    | slotUB hs => exact .inr ⟨_, _, hs, rfl⟩
    | enterUB hs he =>
      exact .inl ⟨_, _, _, _, hs, (TraceM.run_inFrame _ _ _).2
        ⟨_, (TraceM.run_lift_bind _ _ _ _).2 (.inr ⟨_, _, he, rfl⟩), rfl⟩, rfl⟩
    | @answer slots t₁ s₁ args' t₂ s₂ e' hs he ha hne =>
      refine .inl ⟨_, _, _, _, hs, (TraceM.run_inFrame _ _ _).2
        ⟨_, (TraceM.run_lift_bind _ _ _ _).2 (.inl ⟨_, _, _, e', he, ?_, rfl⟩), rfl⟩, rfl⟩
      apply (TraceM.run_except_bind _ _ _ _).2
      rcases e' with ⟨r, t⟩ | ⟨y, t₃, s₃⟩
      · exact .inr (.inr ⟨_, _, ha, rfl⟩)
      · rcases y with er | (p | _)
        · exact .inr (.inl ⟨_, _, _, ha, rfl⟩)
        · exact absurd rfl (hne _ _ _)
        · exact .inl ⟨_, _, _, _, ha, (TraceM.run_except_pure _ _ _).2 rfl,
            by simp [TraceEnd.after]⟩
    | @mistyped slots t₁ s₁ args' t₂ s₂ vs k t₃ s₃ hs he ha hty =>
      refine .inl ⟨_, _, _, _, hs, (TraceM.run_inFrame _ _ _).2
        ⟨_, (TraceM.run_lift_bind _ _ _ _).2 (.inl ⟨_, _, _, _, he,
          (TraceM.run_except_bind _ _ _ _).2 (.inl ⟨_, _, _, (.ok (stuck s!"@{e.name} gives values of types other than its call's result types", [], s₃)), ha, ?_, rfl⟩), rfl⟩), rfl⟩, ?_⟩
      · dsimp only
        simp only [hty, ↓reduceIte]
        exact (TraceM.run_liftExcept _ _ _).2 rfl
      · simp [TraceEnd.after, Except.map, stuck]
    | @leaveUB slots t₁ s₁ args' t₂ s₂ vs k t₃ s₃ r t hs he ha hty hl =>
      refine .inl ⟨_, _, _, _, hs, (TraceM.run_inFrame _ _ _).2
        ⟨_, (TraceM.run_lift_bind _ _ _ _).2 (.inl ⟨_, _, _, _, he,
          (TraceM.run_except_bind _ _ _ _).2 (.inl ⟨_, _, _, (.error (r, t)), ha, ?_, rfl⟩), rfl⟩), rfl⟩, ?_⟩
      · dsimp only
        simp only [hty, ↓reduceIte]
        exact (TraceM.run_lift_bind _ _ _ _).2 (.inr ⟨_, _, hl, rfl⟩)
      · simp [TraceEnd.after, Except.map]
    | @ret slots t₁ s₁ args' t₂ s₂ vs k t₃ s₃ ws t₄ s₄ hs he ha hty hl =>
      refine .inl ⟨_, _, _, _, hs, (TraceM.run_inFrame _ _ _).2
        ⟨_, (TraceM.run_lift_bind _ _ _ _).2 (.inl ⟨_, _, _, _, he,
          (TraceM.run_except_bind _ _ _ _).2 (.inl ⟨_, _, _, (.ok (.ok (.ret (ws, k)), t₄, s₄)), ha, ?_, rfl⟩), rfl⟩), rfl⟩, ?_⟩
      · dsimp only
        simp only [hty, ↓reduceIte]
        exact (TraceM.run_lift_bind _ _ _ _).2 (.inl ⟨_, _, _, _, hl,
          (TraceM.run_except_pure _ _ _).2 rfl, by simp [TraceEnd.after]⟩)
      · simp [TraceEnd.after, Except.map]

end

section

variable {A : Type} {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem]
  {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d]
  [DialectDenote d (TraceM (Step A) (TraceState Mem unit))]

/-- An interactive call that returns, when the places show no step: the
world's rule returns the same steps left, on some arguments and result
types, from some traced state, showing as many steps. A marked
declaration's slots, copies and results show none. -/
theorem CallInteraction.interactCall_ret_ticks (hooks : HooksNoStep A (TraceState Mem unit) d)
    {apply : ExtRule d (Step A) Mem unit} {M : Module d} {name : Name} {ts : List d.Ty}
    {args : List (DVal d)} {rs : List d.Ty}
    {site : List (List Attr)} {n : Nat}
    {enter : (k : Nat) → k ≤ n → Func d → List (DVal d) →
      BodyResult d (TraceM (Step A) (TraceState Mem unit))}
    {s : TraceState Mem unit} {ws : List (DVal d)} {k : Nat} {t : List (Step A)}
    {s' : TraceState Mem unit}
    (h : (CallInteraction.interactCall apply M name ts args rs site n enter).run s
      (.ok (.ok (.ret (ws, k)), t, s'))) :
    ∃ (args' : List (DVal d)) (rs' : List d.Ty) (vs : List (DVal d)) (s₁ : TraceState Mem unit)
      (t' : List (Step A)) (s₁' : TraceState Mem unit),
      (apply M name ts args' rs' n enter).run s₁ (.ok (.ok (.ret (vs, k)), t', s₁')) ∧
        Step.ticks t = Step.ticks t' := by
  have hp := HooksNoStep.places hooks
  unfold CallInteraction.interactCall at h
  split at h
  · next e he =>
    have hname := Module.externAt?_name he
    cases hm : e.marked with
    | false =>
      rw [Func.extCallAwait_unmarked hm, hname] at h
      exact ⟨_, _, _, _, _, _, h, rfl⟩
    | true =>
      generalize hE : (Except.ok (Except.ok (Result.ret (ws, k)), t, s') :
        TraceEnd (Step A) (TraceState Mem unit) (Except Stuck (Result (List (DVal d) × Nat)))) = E at h
      cases (Func.extCallAwait_iff hm).1 h with
      | slotUB => cases hE
      | enterUB => cases hE
      | leaveUB => cases hE
      | mistyped => simp [stuck] at hE
      | answer hs he' ha hne =>
        rename_i e₁
        rcases e₁ with ⟨_, _⟩ | ⟨y, t₃, s₃⟩
        · simp [TraceEnd.after, Except.map] at hE
        · simp only [TraceEnd.after, Except.map, Except.ok.injEq, Prod.mk.injEq] at hE
          obtain ⟨rfl, -, -⟩ := hE
          exact absurd rfl (hne _ _ _)
      | ret hs he' ha hty hl =>
        simp only [Except.ok.injEq, Prod.mk.injEq, Result.ret.injEq] at hE
        obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := hE
        rw [hname] at ha
        refine ⟨_, _, _, _, _, _, ha, ?_⟩
        have h₁ := hp.1 _ _ _ _ hs
        have h₂ := hp.2.1 _ _ _ _ he'
        have h₄ := hp.2.2 _ _ _ _ _ hl
        simp only [TraceEnd.trace] at h₁ h₂ h₄
        simp only [Step.ticks_append, h₁, h₂, h₄]
        omega
  · exact ⟨_, _, _, _, _, _, h, rfl⟩

end

end Koan
