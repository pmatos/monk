import Koan.Execution.TraceStepWays

/-!
# A traced call, one place at a time

A call in the traced layer, once its callee is entered at its entry
block's ops, does what `Func.callBody` says, from a traced state: each
result gets its slot; a frame is entered; the callee receives its
arguments, and its ops run on them; and on each return the call gives its
results, given their slots, and the frame is left. Each step goes on from
the traced state the step before it ended in, after its acts, and each may
hit UB. `Func.TCallPath` names each way such a call ends, and a path of
`Func.traceCall` is exactly one of them (`Func.traceCall_iff`), as
`Func.MemCallPath` does for a call with memory.
-/

namespace Koan

open Memory

variable {B : Type}

namespace TraceM

variable {σ β : Type}

/-- A run of ops, then the results that a call gives for each return: its
other ends, or a return whose results are given, or UB where they are. -/
theorem run_bind_leave {x : ExceptT Stuck (TraceM B σ) (Result (β × Nat))} {c : β → TraceM B σ β}
    {post : Result (β × Nat) → ExceptT Stuck (TraceM B σ) (Result (β × Nat))}
    (hx : post .fuelExhausted = pure .fuelExhausted)
    (hret : ∀ vs k, post (.ret (vs, k)) = ExceptT.lift (c vs) >>= fun ws => pure (.ret (ws, k)))
    {s : σ} {e : TraceEnd B σ (Except Stuck (Result (β × Nat)))} :
    (x >>= post).run s e ↔
      (x.run s e ∧ ∀ p t s', e ≠ .ok (.ok (.ret p), t, s')) ∨
      ∃ vs k t₃ s₃, x.run s (.ok (.ok (.ret (vs, k)), t₃, s₃)) ∧
        ((∃ r t, c vs s₃ (.error (r, t)) ∧ e = .error (r, t₃ ++ t)) ∨
          ∃ ws t₄ s₄, c vs s₃ (.ok (ws, t₄, s₄)) ∧
            e = .ok (.ok (.ret (ws, k)), t₃ ++ t₄, s₄)) := by
  rw [run_except_bind]
  constructor
  · rintro (⟨a, t, s', e', ha, hp, rfl⟩ | ⟨er, t, s', ha, rfl⟩ | ⟨r, t, ha, rfl⟩)
    · cases a with
      | fuelExhausted =>
        rw [hx, run_except_pure] at hp
        subst hp
        exact .inl ⟨by simpa [TraceEnd.after] using ha, fun _ _ _ h => by simp [TraceEnd.after] at h⟩
      | ret p =>
        obtain ⟨vs, k⟩ := p
        rw [hret, run_lift_bind] at hp
        refine .inr ⟨vs, k, t, s', ha, ?_⟩
        rcases hp with ⟨ws, t₄, s₄, e'', hc, hpure, rfl⟩ | ⟨r, t', hc, rfl⟩
        · rw [run_except_pure] at hpure
          subst hpure
          exact .inr ⟨ws, t₄, s₄, hc, by simp [TraceEnd.after]⟩
        · exact .inl ⟨r, t', hc, rfl⟩
    · exact .inl ⟨ha, fun _ _ _ h => nomatch h⟩
    · exact .inl ⟨ha, fun _ _ _ h => nomatch h⟩
  · rintro (⟨h, hne⟩ | ⟨vs, k, t₃, s₃, ha, ⟨r, t, hc, rfl⟩ | ⟨ws, t₄, s₄, hc, rfl⟩⟩)
    · match e, h, hne with
      | .ok (.ok .fuelExhausted, t, s'), h, _ =>
        exact .inl ⟨.fuelExhausted, t, s', _, h, by rw [hx]; exact (run_except_pure _ _ _).2 rfl,
          by simp [TraceEnd.after]⟩
      | .ok (.ok (.ret p), t, s'), _, hne => exact absurd rfl (hne p t s')
      | .ok (.error er, t, s'), h, _ => exact .inr (.inl ⟨er, t, s', h, rfl⟩)
      | .error (r, t), h, _ => exact .inr (.inr ⟨r, t, h, rfl⟩)
    · exact .inl ⟨.ret (vs, k), t₃, s₃, _, ha,
        by rw [hret]; exact (run_lift_bind _ _ _ _).2 (.inr ⟨r, t, hc, rfl⟩), rfl⟩
    · exact .inl ⟨.ret (vs, k), t₃, s₃, _, ha, by
        rw [hret]
        exact (run_lift_bind _ _ _ _).2 (.inl ⟨ws, t₄, s₄, _, hc, (run_except_pure _ _ _).2 rfl, rfl⟩),
        by simp [TraceEnd.after]⟩

end TraceM

variable {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem]
  {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d (TraceM B (TraceState Mem unit))]
  [DialectExtCall d (TraceM B (TraceState Mem unit))]

/-- The ways a traced call of `g` on `args`, entered at its entry block's
ops `body`, ends from the traced state `s`: UB where a result gets its
slot, where the callee receives its arguments, in its ops, or where the
call gives its results; any other end of its ops, which is the call's, with
the frame left; or a return of its ops whose results the call gives, with
the frame left. Each end shows the acts of every step before it. -/
inductive Func.TCallPath (M : Module d) (n : Nat) (g : Func d) (args : List (DVal d))
    (body : List (Operation d)) (s : TraceState Mem unit) :
    TraceEnd B (TraceState Mem unit) (Except Stuck (Result (List (DVal d) × Nat))) → Prop
  | slotUB {r : String} {t : List B} :
      resultSlots (m := TraceM B (TraceState Mem unit)) g.resultAttrsAll g.results s (.error (r, t)) →
      Func.TCallPath M n g args body s (.error (r, t))
  | enterUB {slots : List (Option (DVal d))} {t₁ : List B} {s₁ : TraceState Mem unit} {r : String}
      {t : List B} :
      resultSlots (m := TraceM B (TraceState Mem unit)) g.resultAttrsAll g.results s
        (.ok (slots, t₁, s₁)) →
      enterArgs (m := TraceM B (TraceState Mem unit)) g.paramAttrsAll args
        { s₁ with mem := s₁.mem.enter } (.error (r, t)) →
      Func.TCallPath M n g args body s (.error (r, t₁ ++ t))
  | body {slots : List (Option (DVal d))} {t₁ : List B} {s₁ : TraceState Mem unit}
      {args' : List (DVal d)} {t₂ : List B} {s₂ : TraceState Mem unit}
      {e : TraceEnd B (TraceState Mem unit) (Except Stuck (Result (List (DVal d) × Nat)))} :
      resultSlots (m := TraceM B (TraceState Mem unit)) g.resultAttrsAll g.results s
        (.ok (slots, t₁, s₁)) →
      enterArgs (m := TraceM B (TraceState Mem unit)) g.paramAttrsAll args
        { s₁ with mem := s₁.mem.enter } (.ok (args', t₂, s₂)) →
      Func.traceOps B M n g (g.bindParams args') body s₂ e →
      (∀ p t s', e ≠ .ok (.ok (.ret p), t, s')) →
      Func.TCallPath M n g args body s
        (TraceEnd.after t₁ ((e.after t₂).map fun r =>
          (r.1, r.2.1, ({ r.2.2 with mem := r.2.2.mem.exit } : TraceState Mem unit))))
  | leaveUB {slots : List (Option (DVal d))} {t₁ : List B} {s₁ : TraceState Mem unit}
      {args' : List (DVal d)} {t₂ : List B} {s₂ : TraceState Mem unit} {vs : List (DVal d)}
      {k : Nat} {t₃ : List B} {s₃ : TraceState Mem unit} {r : String} {t : List B} :
      resultSlots (m := TraceM B (TraceState Mem unit)) g.resultAttrsAll g.results s
        (.ok (slots, t₁, s₁)) →
      enterArgs (m := TraceM B (TraceState Mem unit)) g.paramAttrsAll args
        { s₁ with mem := s₁.mem.enter } (.ok (args', t₂, s₂)) →
      Func.traceOps B M n g (g.bindParams args') body s₂ (.ok (.ok (.ret (vs, k)), t₃, s₃)) →
      leaveResults (m := TraceM B (TraceState Mem unit)) g.resultAttrsAll slots vs s₃
        (.error (r, t)) →
      Func.TCallPath M n g args body s (.error (r, t₁ ++ (t₂ ++ (t₃ ++ t))))
  | ret {slots : List (Option (DVal d))} {t₁ : List B} {s₁ : TraceState Mem unit}
      {args' : List (DVal d)} {t₂ : List B} {s₂ : TraceState Mem unit} {vs : List (DVal d)}
      {k : Nat} {t₃ : List B} {s₃ : TraceState Mem unit} {ws : List (DVal d)} {t₄ : List B}
      {s₄ : TraceState Mem unit} :
      resultSlots (m := TraceM B (TraceState Mem unit)) g.resultAttrsAll g.results s
        (.ok (slots, t₁, s₁)) →
      enterArgs (m := TraceM B (TraceState Mem unit)) g.paramAttrsAll args
        { s₁ with mem := s₁.mem.enter } (.ok (args', t₂, s₂)) →
      Func.traceOps B M n g (g.bindParams args') body s₂ (.ok (.ok (.ret (vs, k)), t₃, s₃)) →
      leaveResults (m := TraceM B (TraceState Mem unit)) g.resultAttrsAll slots vs s₃
        (.ok (ws, t₄, s₄)) →
      Func.TCallPath M n g args body s
        (.ok (.ok (.ret (ws, k)), t₁ ++ (t₂ ++ (t₃ ++ t₄)), { s₄ with mem := s₄.mem.exit }))

variable {M : Module d} {n : Nat} {g : Func d} {args : List (DVal d)} {body : List (Operation d)}
  {s : TraceState Mem unit}

/-- The paths of a traced call, once its callee is entered, are its ways
to end. -/
theorem Func.traceCall_iff
    {e : TraceEnd B (TraceState Mem unit) (Except Stuck (Result (List (DVal d) × Nat)))} :
    Func.traceCall B M n g args body s e ↔ Func.TCallPath M n g args body s e := by
  show (Func.callBody (m := TraceM B (TraceState Mem unit)) _ g args body).run s e ↔ _
  rw [Func.callBody, TraceM.run_lift_bind]
  constructor
  · rintro (⟨slots, t₁, s₁, e', hs, h, rfl⟩ | ⟨r, t, hs, rfl⟩)
    · obtain ⟨e'', hin, rfl⟩ := (TraceM.run_inFrame _ _ _).1 h
      rcases (TraceM.run_lift_bind _ _ _ _).1 hin with ⟨args', t₂, s₂, e₃, he, hb, rfl⟩ |
        ⟨r, t, he, rfl⟩
      · rcases (TraceM.run_bind_leave (by rfl) (by intros; rfl)).1 hb with ⟨hr, hne⟩ |
          ⟨vs, k, t₃, s₃, hr, ⟨r, t, hc, rfl⟩ | ⟨ws, t₄, s₄, hc, rfl⟩⟩
        · exact .body hs he hr hne
        · exact .leaveUB hs he hr hc
        · exact .ret hs he hr hc
      · exact .enterUB hs he
    · exact .slotUB hs
  · intro h
    cases h with
    | slotUB hs => exact .inr ⟨_, _, hs, rfl⟩
    | enterUB hs he =>
      exact .inl ⟨_, _, _, _, hs, (TraceM.run_inFrame _ _ _).2
        ⟨_, (TraceM.run_lift_bind _ _ _ _).2 (.inr ⟨_, _, he, rfl⟩), rfl⟩, rfl⟩
    | body hs he hr hne =>
      exact .inl ⟨_, _, _, _, hs, (TraceM.run_inFrame _ _ _).2
        ⟨_, (TraceM.run_lift_bind _ _ _ _).2 (.inl ⟨_, _, _, _, he,
          (TraceM.run_bind_leave (by rfl) (by intros; rfl)).2 (.inl ⟨hr, hne⟩), rfl⟩), rfl⟩, rfl⟩
    | leaveUB hs he hr hc =>
      exact .inl ⟨_, _, _, _, hs, (TraceM.run_inFrame _ _ _).2
        ⟨_, (TraceM.run_lift_bind _ _ _ _).2 (.inl ⟨_, _, _, _, he,
          (TraceM.run_bind_leave (by rfl) (by intros; rfl)).2
            (.inr ⟨_, _, _, _, hr, .inl ⟨_, _, hc, rfl⟩⟩), rfl⟩), rfl⟩, rfl⟩
    | ret hs he hr hc =>
      exact .inl ⟨_, _, _, _, hs, (TraceM.run_inFrame _ _ _).2
        ⟨_, (TraceM.run_lift_bind _ _ _ _).2 (.inl ⟨_, _, _, _, he,
          (TraceM.run_bind_leave (by rfl) (by intros; rfl)).2
            (.inr ⟨_, _, _, _, hr, .inr ⟨_, _, _, hc, rfl⟩⟩), rfl⟩), rfl⟩, rfl⟩

omit [DialectCall d] [DialectExtCall d (TraceM B (TraceState Mem unit))] in
/-- With the default hooks at the callee's places, the paths of what a call
does once its callee is entered are those of the callee's body from the
traced state with a frame entered, each leaving it. -/
theorem Func.callBody_traceRun_default (hg : g.HooksDefaultAt (TraceM B (TraceState Mem unit)))
    {run : Func d → Env d → List (Operation d) →
      ExceptT Stuck (TraceM B (TraceState Mem unit)) (Result (List (DVal d) × Nat))}
    {genv : Env d} (hen : g.enter args = .ok (body, genv))
    {e : TraceEnd B (TraceState Mem unit) (Except Stuck (Result (List (DVal d) × Nat)))} :
    (Func.callBody run g args body).run s e ↔
      ∃ e₁, (run g genv body).run { s with mem := s.mem.enter } e₁ ∧
        e = e₁.map fun r =>
          (r.1, r.2.1, ({ r.2.2 with mem := r.2.2.mem.exit } : TraceState Mem unit)) := by
  rw [Func.callBody_defaults_at hg hen]
  exact TraceM.run_inFrame _ _ _

/-- With the default hooks at the callee's places, the paths of a traced
call, once its callee is entered, are those of its ops from the traced
state with a frame entered, each leaving it. -/
theorem Func.traceCall_iff_default (hg : g.HooksDefaultAt (TraceM B (TraceState Mem unit)))
    {genv : Env d}
    (hen : g.enter args = .ok (body, genv))
    {e : TraceEnd B (TraceState Mem unit) (Except Stuck (Result (List (DVal d) × Nat)))} :
    Func.traceCall B M n g args body s e ↔
      ∃ e₁, Func.traceOps B M n g genv body { s with mem := s.mem.enter } e₁ ∧
        e = e₁.map fun r =>
          (r.1, r.2.1, ({ r.2.2 with mem := r.2.2.mem.exit } : TraceState Mem unit)) :=
  Func.callBody_traceRun_default hg hen

end Koan
