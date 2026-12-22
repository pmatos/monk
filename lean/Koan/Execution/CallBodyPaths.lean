import Koan.Execution.TraceEnters

/-!
# A call's body, one place at a time, whatever runs its ops

A call, once its callee is entered at its entry block's ops, does what
`Func.callBody` says around a run of the callee's ops: each result gets its
slot; a frame is entered; the callee receives its arguments, and its ops
run on them; and on each return the call gives its results, given their
slots, and the frame is left. `Func.TCallPath`
(`Koan.Execution.TraceCallPath`) names each way such a call ends when the
traced interpreter runs the ops. A run with callbacks runs them by its own
protocol, so `Func.CallPath` names the same ways for any run of the ops
(`Func.callBody_iff`), and a tail call's for any run (`Func.tailBody_iff`).
A call runs out of fuel, or hits UB in its callee's ops, exactly where the
ops do after one of its entries (`Func.callBody_exh_iff`,
`Func.callBody_of_enters_ub`), and so does a tail call
(`Func.tailBody_exh_iff`, `Func.tailBody_of_enters_ub`).
-/

namespace Koan

open Memory

variable {B : Type} {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem]
  {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d]
  [DialectDenote d (TraceM B (TraceState Mem unit))]

/-- The ways a call of `g` on `args`, entered at its entry block's ops
`body`, whose ops `run` runs, ends from the traced state `s`: UB where a
result gets its slot, where the callee receives its arguments, in its ops,
or where the call gives its results; any other end of its ops, which is the
call's, with the frame left; or a return of its ops whose results the call
gives, with the frame left. -/
inductive Func.CallPath
    (run : Func d → Env d → List (Operation d) →
      ExceptT Stuck (TraceM B (TraceState Mem unit)) (Result (List (DVal d) × Nat)))
    (g : Func d) (args : List (DVal d)) (body : List (Operation d)) (s : TraceState Mem unit) :
    TraceEnd B (TraceState Mem unit) (Except Stuck (Result (List (DVal d) × Nat))) → Prop
  | slotUB {r : String} {t : List B} :
      resultSlots (m := TraceM B (TraceState Mem unit)) g.resultAttrsAll g.results s (.error (r, t)) →
      Func.CallPath run g args body s (.error (r, t))
  | enterUB {slots : List (Option (DVal d))} {t₁ : List B} {s₁ : TraceState Mem unit} {r : String}
      {t : List B} :
      resultSlots (m := TraceM B (TraceState Mem unit)) g.resultAttrsAll g.results s
        (.ok (slots, t₁, s₁)) →
      enterArgs (m := TraceM B (TraceState Mem unit)) g.paramAttrsAll args
        { s₁ with mem := s₁.mem.enter } (.error (r, t)) →
      Func.CallPath run g args body s (.error (r, t₁ ++ t))
  | body {slots : List (Option (DVal d))} {t₁ : List B} {s₁ : TraceState Mem unit}
      {args' : List (DVal d)} {t₂ : List B} {s₂ : TraceState Mem unit}
      {e : TraceEnd B (TraceState Mem unit) (Except Stuck (Result (List (DVal d) × Nat)))} :
      resultSlots (m := TraceM B (TraceState Mem unit)) g.resultAttrsAll g.results s
        (.ok (slots, t₁, s₁)) →
      enterArgs (m := TraceM B (TraceState Mem unit)) g.paramAttrsAll args
        { s₁ with mem := s₁.mem.enter } (.ok (args', t₂, s₂)) →
      (run g (g.bindParams args') body).run s₂ e →
      (∀ p t s', e ≠ .ok (.ok (.ret p), t, s')) →
      Func.CallPath run g args body s
        (TraceEnd.after t₁ ((e.after t₂).map fun r =>
          (r.1, r.2.1, ({ r.2.2 with mem := r.2.2.mem.exit } : TraceState Mem unit))))
  | leaveUB {slots : List (Option (DVal d))} {t₁ : List B} {s₁ : TraceState Mem unit}
      {args' : List (DVal d)} {t₂ : List B} {s₂ : TraceState Mem unit} {vs : List (DVal d)}
      {k : Nat} {t₃ : List B} {s₃ : TraceState Mem unit} {r : String} {t : List B} :
      resultSlots (m := TraceM B (TraceState Mem unit)) g.resultAttrsAll g.results s
        (.ok (slots, t₁, s₁)) →
      enterArgs (m := TraceM B (TraceState Mem unit)) g.paramAttrsAll args
        { s₁ with mem := s₁.mem.enter } (.ok (args', t₂, s₂)) →
      (run g (g.bindParams args') body).run s₂ (.ok (.ok (.ret (vs, k)), t₃, s₃)) →
      leaveResults (m := TraceM B (TraceState Mem unit)) g.resultAttrsAll slots vs s₃
        (.error (r, t)) →
      Func.CallPath run g args body s (.error (r, t₁ ++ (t₂ ++ (t₃ ++ t))))
  | ret {slots : List (Option (DVal d))} {t₁ : List B} {s₁ : TraceState Mem unit}
      {args' : List (DVal d)} {t₂ : List B} {s₂ : TraceState Mem unit} {vs : List (DVal d)}
      {k : Nat} {t₃ : List B} {s₃ : TraceState Mem unit} {ws : List (DVal d)} {t₄ : List B}
      {s₄ : TraceState Mem unit} :
      resultSlots (m := TraceM B (TraceState Mem unit)) g.resultAttrsAll g.results s
        (.ok (slots, t₁, s₁)) →
      enterArgs (m := TraceM B (TraceState Mem unit)) g.paramAttrsAll args
        { s₁ with mem := s₁.mem.enter } (.ok (args', t₂, s₂)) →
      (run g (g.bindParams args') body).run s₂ (.ok (.ok (.ret (vs, k)), t₃, s₃)) →
      leaveResults (m := TraceM B (TraceState Mem unit)) g.resultAttrsAll slots vs s₃
        (.ok (ws, t₄, s₄)) →
      Func.CallPath run g args body s
        (.ok (.ok (.ret (ws, k)), t₁ ++ (t₂ ++ (t₃ ++ t₄)), { s₄ with mem := s₄.mem.exit }))

variable {run : Func d → Env d → List (Operation d) →
    ExceptT Stuck (TraceM B (TraceState Mem unit)) (Result (List (DVal d) × Nat))}
  {g : Func d} {args : List (DVal d)} {body : List (Operation d)} {s : TraceState Mem unit}

/-- The paths of what a call does once its callee is entered are its ways
to end. -/
theorem Func.callBody_iff
    {e : TraceEnd B (TraceState Mem unit) (Except Stuck (Result (List (DVal d) × Nat)))} :
    (Func.callBody run g args body).run s e ↔ Func.CallPath run g args body s e := by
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

/-- A call runs out of fuel exactly where its callee's ops do, after one of
its entries, its frame left. -/
theorem Func.callBody_exh_iff {mt : List B} {s' : TraceState Mem unit} :
    (Func.callBody run g args body).run s (.ok (.ok .fuelExhausted, mt, s')) ↔
      ∃ t s₁ env mt₁ s₂, Func.TEnters B g args s t s₁ env ∧
        (run g env body).run s₁ (.ok (.ok .fuelExhausted, mt₁, s₂)) ∧
        mt = t ++ mt₁ ∧ s' = { s₂ with mem := s₂.mem.exit } := by
  rw [Func.callBody_iff]
  constructor
  · intro h
    generalize hE : (Except.ok (Except.ok Result.fuelExhausted, mt, s') :
      TraceEnd B (TraceState Mem unit) (Except Stuck (Result (List (DVal d) × Nat)))) = E at h
    cases h with
    | slotUB => cases hE
    | enterUB => cases hE
    | leaveUB => cases hE
    | ret => cases hE
    | @body slots t₁ s₁ args' t₂ s₂ e hs he hr hne =>
      rcases e with ⟨_, _⟩ | ⟨y, t₃, s₃⟩
      · cases hE
      simp only [TraceEnd.after, Except.map, Except.ok.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl, rfl⟩ := hE
      exact ⟨_, _, _, _, _, ⟨slots, t₁, s₁, args', t₂, hs, he, rfl, rfl⟩, hr,
        (List.append_assoc _ _ _).symm, rfl⟩
  · rintro ⟨t, s₁, env, mt₁, s₂, ⟨slots, t₁, s₃, args', t₂, hs, he, rfl, rfl⟩, hr, rfl, rfl⟩
    have := Func.CallPath.body (run := run) (body := body) hs he hr (fun _ _ _ h => nomatch h)
    simpa [TraceEnd.after, Except.map, List.append_assoc] using this

/-- UB of a callee's ops, after one of its call's entries, is UB of the
call. -/
theorem Func.callBody_of_enters_ub {t : List B} {s₁ : TraceState Mem unit} {env : Env d}
    {r : String} {mt : List B} (hE : Func.TEnters B g args s t s₁ env)
    (h : (run g env body).run s₁ (.error (r, mt))) :
    (Func.callBody run g args body).run s (.error (r, t ++ mt)) := by
  obtain ⟨slots, t₁, s₂, args', t₂, hs, he, rfl, rfl⟩ := hE
  have := Func.CallPath.body (run := run) (body := body) hs he h (fun _ _ _ h => nomatch h)
  rw [Func.callBody_iff]
  simpa [TraceEnd.after, Except.map, List.append_assoc] using this

omit [DecidableEq d.Ty] in
/-- The paths of a tail call once its callee is entered: UB where the
callee receives its arguments, or a path of its ops after that, from the
traced state with the caller's frame left and a fresh one entered. -/
theorem Func.tailBody_iff
    {e : TraceEnd B (TraceState Mem unit) (Except Stuck (Result (List (DVal d) × Nat)))} :
    (Func.tailBody run g args body).run s e ↔
      (∃ r t, enterArgs (m := TraceM B (TraceState Mem unit)) g.paramAttrsAll args
        { s with mem := s.mem.exit.enter } (.error (r, t)) ∧ e = .error (r, t)) ∨
      ∃ args' t₁ s₁ e₁, enterArgs (m := TraceM B (TraceState Mem unit)) g.paramAttrsAll args
          { s with mem := s.mem.exit.enter } (.ok (args', t₁, s₁)) ∧
        (run g (g.bindParams args') body).run s₁ e₁ ∧ e = e₁.after t₁ := by
  rw [Func.tailBody, TraceM.run_inTail, TraceM.run_lift_bind, or_comm]

omit [DecidableEq d.Ty] in
/-- A tail call runs out of fuel exactly where its callee's ops do, after
one of its entries. -/
theorem Func.tailBody_exh_iff {mt : List B} {s' : TraceState Mem unit} :
    (Func.tailBody run g args body).run s (.ok (.ok .fuelExhausted, mt, s')) ↔
      ∃ t s₁ env mt₁, Func.TTailEnters B g args s t s₁ env ∧
        (run g env body).run s₁ (.ok (.ok .fuelExhausted, mt₁, s')) ∧ mt = t ++ mt₁ := by
  rw [Func.tailBody_iff]
  constructor
  · rintro (⟨r, t, -, h⟩ | ⟨args', t₁, s₁, e₁, he, hr, h⟩)
    · cases h
    rcases e₁ with ⟨_, _⟩ | ⟨y, t₃, s₃⟩
    · cases h
    simp only [TraceEnd.after, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨_, _, _, _, ⟨args', he, rfl⟩, hr, rfl⟩
  · rintro ⟨t, s₁, env, mt₁, ⟨args', he, rfl⟩, hr, rfl⟩
    exact .inr ⟨args', t, s₁, _, he, hr, rfl⟩

omit [DecidableEq d.Ty] in
/-- UB of a tail callee's ops, after one of its entries, is UB of the tail
call. -/
theorem Func.tailBody_of_enters_ub {t : List B} {s₁ : TraceState Mem unit} {env : Env d}
    {r : String} {mt : List B} (hE : Func.TTailEnters B g args s t s₁ env)
    (h : (run g env body).run s₁ (.error (r, mt))) :
    (Func.tailBody run g args body).run s (.error (r, t ++ mt)) := by
  obtain ⟨args', he, rfl⟩ := hE
  exact Func.tailBody_iff.2 (.inr ⟨args', t, s₁, _, he, h, rfl⟩)

end Koan
