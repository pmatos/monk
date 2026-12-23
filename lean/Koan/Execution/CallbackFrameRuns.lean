import Koan.Execution.CallbackCfg

/-!
# Runs of a marked call that waits inside its frame

A configuration that waits for the world inside a marked declaration's frame
(`CCfg.framed`) runs what is left of the call (`framedCall`) and then its
caller. Its runs are those of the waiting declaration's exchange, carried
through the results that the call gives and the frame left: a path of the
exchange that does not return is the configuration's, with the frame left
(`CCfg.framed_of_exchange`); a callback that returns goes on with the
exchange at the values it returned (`framedCall_back`); and a response that
finishes the call gives its results, leaves the frame, and resumes the caller
(`framedCall_finish`). Each continuation is shown by a path that holds after a
trace (`run_after_bind`, `run_after_leaveFrame`). What is left of the call
returns with at most its fuel (`framedCall_left_le`), so its caller resumes
alike at any larger fuel (`framed_resume`). An exchange does so too
(`exchange_left_le`, `resume_le`).
-/

namespace Koan.CallInteraction

open Memory

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  {A N : Type} [DecidableEq N] {w : N → Nat} [DialectDenote d (TraceM (Step A) (TraceState N w))]
  (respond : Respond d (TraceM (Step A) (TraceState N w))) (M : Module d)

omit [DecidableEq d.Ty] [DialectSignature d] [DialectCall d] [DecidableEq N]
  [DialectDenote d (TraceM (Step A) (TraceState N w))] in
/-- An exchange returns with at most the steps of fuel it was given. -/
theorem exchange_left_le (r : CallBoundary d → TraceM (Step A) (TraceState N w) (CallResponse d))
    (ent : Nat → Func d → List (DVal d) → BodyResult d (TraceM (Step A) (TraceState N w))) :
    ∀ n phase s (vs : List (DVal d)) k t s',
      (exchange r n (fun k _ => ent k) n (Nat.le_refl _) phase).run s (.ok (.ok (.ret (vs, k)), t, s')) →
      k ≤ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro phase s vs k t s' h
    rw [exchange.eq_def] at h
    rcases (TraceM.run_lift_bind _ _ _ _).1 h with ⟨resp, t₁, s₁, e₁, -, h₁, he⟩ | ⟨_, _, -, he⟩
    · cases resp with
      | finish vs' =>
        cases (TraceM.run_except_pure _ _ _).1 h₁
        simp only [TraceEnd.after, Except.ok.injEq, Prod.mk.injEq, Result.ret.injEq] at he
        omega
      | invoke g vs' =>
        rcases (TraceM.run_except_bind _ _ _ _).1 h₁ with
          ⟨out, t₂, s₂, e₂, -, h₂, rfl⟩ | ⟨_, _, _, -, rfl⟩ | ⟨_, _, -, rfl⟩
        · cases out with
          | fuelExhausted =>
            cases (TraceM.run_except_pure _ _ _).1 h₂
            simp [TraceEnd.after] at he
          | ret p =>
            obtain ⟨ret, k₁⟩ := p
            cases n with
            | zero =>
              cases (TraceM.run_except_pure _ _ _).1 h₂
              simp [TraceEnd.after] at he
            | succ m =>
              rcases e₂ with ⟨_, _⟩ | ⟨y, t₃, s₃⟩
              · simp [TraceEnd.after] at he
              · simp only [TraceEnd.after, Except.ok.injEq, Prod.mk.injEq] at he
                obtain ⟨rfl, -, -⟩ := he
                have h₂ : (exchange r (m + 1) (fun k _ => ent k) (min k₁ m) (by omega) (.returned ret)).run
                    s₂ (.ok (.ok (.ret (vs, k)), t₃, s₃)) := h₂
                rw [exchange_bound] at h₂
                have := ih (min k₁ m) (by omega) _ _ _ _ _ _ h₂
                omega
        · simp [TraceEnd.after] at he
        · simp [TraceEnd.after] at he
    · simp at he

/-- A resumed caller runs the same at any fuel at least the steps its
callee returned with. -/
theorem resume_le {n k : Nat} (hk : k ≤ n) (f : Func d) (env : Env d) (o : Operation d)
    (os : List (Operation d)) (name : Name) (vs : List (DVal d)) :
    resume respond M n f env o os name (.ret (vs, k)) = resume respond M k f env o os name (.ret (vs, k)) := by
  simp only [resume, Nat.min_eq_left hk, Nat.min_self]

omit [DecidableEq d.Ty] [DialectSignature d] [DialectCall d] [DecidableEq N] in
/-- A computation whose paths from `s` hold after the trace `t` of another's
from `s'` keeps them so with what follows. -/
theorem run_after_bind {ε α β : Type} {x y : ExceptT ε (TraceM (Step A) (TraceState N w)) α}
    {t : List (Step A)} {s s' : TraceState N w}
    (h : ∀ E, y.run s' E → x.run s (E.after t)) (f : α → ExceptT ε (TraceM (Step A) (TraceState N w)) β) :
    ∀ E, (y >>= f).run s' E → (x >>= f).run s (E.after t) := by
  intro E hE
  rcases (TraceM.run_except_bind _ _ _ _).1 hE with
    ⟨a, t₁, s₁, e', hy, hf, rfl⟩ | ⟨er, t₁, s₁, hy, rfl⟩ | ⟨r, t₁, hy, rfl⟩
  · exact (TraceM.run_except_bind _ _ _ _).2 (.inl ⟨a, t ++ t₁, s₁, e', h _ hy, hf, TraceEnd.after_after _ _ _⟩)
  · exact (TraceM.run_except_bind _ _ _ _).2 (.inr (.inl ⟨er, t ++ t₁, s₁, h _ hy, rfl⟩))
  · exact (TraceM.run_except_bind _ _ _ _).2 (.inr (.inr ⟨r, t ++ t₁, h _ hy, rfl⟩))

omit [DecidableEq d.Ty] [DialectSignature d] [DialectCall d] in
/-- And with its frame left. -/
theorem run_after_leaveFrame {α : Type} {x y : ExceptT Stuck (TraceM (Step A) (TraceState N w)) α}
    {t : List (Step A)} {s s' : TraceState N w} (h : ∀ E, y.run s' E → x.run s (E.after t)) :
    ∀ E, (leaveFrame y).run s' E → (leaveFrame x).run s (E.after t) := fun _ ⟨e', hy, he⟩ =>
  ⟨e'.after t, h _ hy, by rw [he, map_exit_after]⟩

omit [DialectCall d] [DecidableEq N] in
/-- The results that a marked call gives keep the fuel the world left it. -/
theorem leaveCall_left {name : Name} {as : List (List Attr)} {slots : List (Option (DVal d))}
    {rs : List d.Ty} {vs ws : List (DVal d)} {k k' : Nat} {s s' : TraceState N w} {t : List (Step A)}
    (h : (leaveCall name as slots rs (.ret (vs, k))).run s (.ok (.ok (.ret (ws, k')), t, s'))) : k' = k := by
  simp only [leaveCall] at h
  split at h
  · rcases (TraceM.run_lift_bind _ _ _ _).1 h with ⟨_, _, _, _, -, hp, he⟩ | ⟨_, _, -, he⟩
    · cases (TraceM.run_except_pure _ _ _).1 hp
      simp only [TraceEnd.after, Except.ok.injEq, Prod.mk.injEq, Result.ret.injEq] at he
      exact he.1.2
    · cases he
  · cases (TraceM.run_liftExcept _ _ _).1 h

/-- What is left of a marked call returns with at most the steps of fuel it
was given. -/
theorem framedCall_left_le {n : Nat} {name : Name} {ts : List d.Ty} {as : List (List Attr)}
    {slots : List (Option (DVal d))} {rs : List d.Ty} {phase : CallBoundary d} {s s' : TraceState N w}
    {ws : List (DVal d)} {k : Nat} {t : List (Step A)}
    (h : (framedCall respond M n name ts as slots rs phase).run s (.ok (.ok (.ret (ws, k)), t, s'))) :
    k ≤ n := by
  obtain ⟨e', hx, he⟩ := h
  rcases e' with ⟨_, _⟩ | ⟨y, t', s''⟩
  · cases he
  simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, -, -⟩ := he
  rcases (TraceM.run_except_bind _ _ _ _).1 hx with
    ⟨a, t₁, s₁, e₁, hr, hl, he⟩ | ⟨_, _, _, -, he⟩ | ⟨_, _, -, he⟩
  · cases a with
    | fuelExhausted =>
      cases (TraceM.run_except_pure _ _ _).1 hl
      simp [TraceEnd.after] at he
    | ret p =>
      obtain ⟨vs, k₁⟩ := p
      rcases e₁ with ⟨_, _⟩ | ⟨y₁, t₂, s₂⟩
      · simp [TraceEnd.after] at he
      simp only [TraceEnd.after, Except.ok.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, -, -⟩ := he
      rw [leaveCall_left hl]
      exact exchange_left_le _ _ n phase s vs k₁ t₁ s₁ hr
  · simp at he
  · simp at he

/-- A marked call waiting inside its frame runs alike whatever fuel its
caller resumes with, at least the call's. -/
theorem framed_resume (b m : Nat) (hb : b ≤ m) (f : Func d) (env : Env d) (o : Operation d)
    (os : List (Operation d)) (name : Name) (ts : List d.Ty) (as : List (List Attr))
    (slots : List (Option (DVal d))) (phase : CallBoundary d) {s : TraceState N w}
    {E : CompletedEnd d (Step A) (TraceState N w)} :
    (framedCall respond M b name ts as slots (returnTypes o.op) phase >>=
      resume respond M m f env o os name).run s E ↔
    (framedCall respond M b name ts as slots (returnTypes o.op) phase >>=
      resume respond M b f env o os name).run s E := by
  have same : ∀ a t s', (framedCall respond M b name ts as slots (returnTypes o.op) phase).run s
      (.ok (.ok a, t, s')) →
      resume respond M m f env o os name a = resume respond M b f env o os name a := fun a t s' hx => by
    cases a with
    | fuelExhausted => rfl
    | ret p =>
      have hk := framedCall_left_le respond M hx
      rw [resume_le respond M hk, resume_le respond M (Nat.le_trans hk hb)]
  rw [TraceM.run_except_bind, TraceM.run_except_bind]
  constructor
  · rintro (⟨a, t, s', e', hx, hf, he⟩ | h)
    · exact .inl ⟨a, t, s', e', hx, same a t s' hx ▸ hf, he⟩
    · exact .inr h
  · rintro (⟨a, t, s', e', hx, hf, he⟩ | h)
    · exact .inl ⟨a, t, s', e', hx, (same a t s' hx).symm ▸ hf, he⟩
    · exact .inr h

/-- A path of a waiting declaration's exchange that does not return is a path
of the marked call waiting inside its frame, with the frame left. -/
theorem CCfg.framed_of_exchange {n : Nat} {f : Func d} {env : Env d} {o : Operation d}
    {os : List (Operation d)} {name : Name} {ts : List d.Ty} {as : List (List Attr)}
    {slots : List (Option (DVal d))} {phase : CallBoundary d} {s : TraceState N w}
    {E : CompletedEnd d (Step A) (TraceState N w)}
    (hx : (exchange (respond M name ts (requestedResults (returnTypes o.op) slots)) n
      (fun k _ => enter respond M k) n (Nat.le_refl _) phase).run s E)
    (hne : ∀ p t s', E ≠ .ok (.ok (.ret p), t, s')) :
    ((CCfg.framed f env o os name ts as slots phase s).body respond M n).run s
      (E.map fun r => (r.1, r.2.1, ({ r.2.2 with mem := r.2.2.mem.exit } : TraceState N w))) := by
  simp only [CCfg.body, framedCall]
  rcases E with ⟨r, t⟩ | ⟨y, t, s'⟩
  · exact (TraceM.run_except_bind _ _ _ _).2 (.inr (.inr ⟨r, t, ⟨_, (TraceM.run_except_bind _ _ _ _).2
      (.inr (.inr ⟨r, t, hx, rfl⟩)), rfl⟩, rfl⟩))
  rcases y with er | r
  · exact (TraceM.run_except_bind _ _ _ _).2 (.inr (.inl ⟨er, t, { s' with mem := s'.mem.exit },
      ⟨.ok (.error er, t, s'), (TraceM.run_except_bind _ _ _ _).2 (.inr (.inl ⟨er, t, s', hx, rfl⟩)), rfl⟩, rfl⟩))
  cases r with
  | ret p => exact absurd rfl (hne p t s')
  | fuelExhausted =>
    refine (TraceM.run_except_bind _ _ _ _).2 (.inl ⟨.fuelExhausted, t, { s' with mem := s'.mem.exit },
      .ok (.ok .fuelExhausted, [], { s' with mem := s'.mem.exit }),
      ⟨.ok (.ok .fuelExhausted, t, s'), (TraceM.run_except_bind _ _ _ _).2 (.inl ⟨.fuelExhausted, t, s', _, hx,
        (TraceM.run_except_pure _ _ _).2 rfl, by simp [TraceEnd.after]⟩), rfl⟩,
      (TraceM.run_except_pure _ _ _).2 rfl, by simp [TraceEnd.after, Except.map]⟩)

/-- A callback from inside a marked call's frame that returns goes on with
the exchange at the values it returned. -/
theorem framedCall_back {m k : Nat} {name : Name} {ts : List d.Ty} {as : List (List Attr)}
    {slots : List (Option (DVal d))} {rs : List d.Ty} {phase : CallBoundary d}
    {s s₁ s₂ : TraceState N w} {g : Func d} {vs ret : List (DVal d)} {t t' : List (Step A)}
    (hresp : respond M name ts (requestedResults rs slots) phase s (.ok (.invoke g vs, t, s₁)))
    (hx : (enter respond M (m + 1) g vs).run s₁ (.ok (.ok (.ret (ret, k)), t', s₂))) :
    ∀ E, (framedCall respond M (min k m) name ts as slots rs (.returned ret)).run s₂ E →
      (framedCall respond M (m + 1) name ts as slots rs phase).run s (E.after (t ++ t')) := by
  have inner : ∀ E, (exchange (respond M name ts (requestedResults rs slots)) (min k m)
      (fun k _ => enter respond M k) (min k m) (Nat.le_refl _) (.returned ret)).run s₂ E →
      (exchange (respond M name ts (requestedResults rs slots)) (m + 1) (fun k _ => enter respond M k) (m + 1)
        (Nat.le_refl _) phase).run s (E.after (t ++ t')) := by
    intro E hE
    rw [exchange.eq_def]
    refine (TraceM.run_lift_bind _ _ _ _).2 (.inl ⟨.invoke g vs, t, s₁, E.after t', hresp, ?_,
      (TraceEnd.after_after _ _ _).symm⟩)
    refine (TraceM.run_except_bind _ _ _ _).2 (.inl ⟨.ret (ret, k), t', s₂, E, hx, ?_, rfl⟩)
    show ExceptT.run (exchange (respond M name ts (requestedResults rs slots)) (m + 1)
      (fun k _ => enter respond M k) (min k m) _ (.returned ret)) s₂ E
    rw [exchange_bound]
    exact hE
  exact run_after_leaveFrame (run_after_bind inner _)

/-- A response that finishes a marked call gives its results, leaves the
frame, and the call returns them with all its fuel. -/
theorem framedCall_finish {n : Nat} {name : Name} {ts : List d.Ty} {as : List (List Attr)}
    {slots : List (Option (DVal d))} {rs : List d.Ty} {phase : CallBoundary d}
    {s s₁ s₂ : TraceState N w} {vs ws : List (DVal d)} {t t' : List (Step A)}
    (hresp : respond M name ts (requestedResults rs slots) phase s (.ok (.finish vs, t, s₁)))
    (hty : vs.map (·.1) = requestedResults rs slots)
    (hl : leaveResults (m := TraceM (Step A) (TraceState N w)) as slots (fillSlots slots vs) s₁
      (.ok (ws, t', s₂))) :
    (framedCall respond M n name ts as slots rs phase).run s
      (.ok (.ok (.ret (ws, n)), t ++ t', { s₂ with mem := s₂.mem.exit })) := by
  refine ⟨.ok (.ok (.ret (ws, n)), t ++ t', s₂), ?_, rfl⟩
  rw [exchange.eq_def]
  refine (TraceM.run_except_bind _ _ _ _).2 (.inl ⟨.ret (vs, n), t, s₁, .ok (.ok (.ret (ws, n)), t', s₂),
    (TraceM.run_lift_bind _ _ _ _).2 (.inl ⟨.finish vs, t, s₁, .ok (.ok (.ret (vs, n)), [], s₁), hresp,
      (TraceM.run_except_pure _ _ _).2 rfl, by simp [TraceEnd.after]⟩), ?_, rfl⟩)
  simp only [leaveCall, hty, ite_true]
  exact (TraceM.run_lift_bind _ _ _ _).2 (.inl ⟨ws, t', s₂, _, hl, (TraceM.run_except_pure _ _ _).2 rfl,
    by simp [TraceEnd.after]⟩)

/-- Each path of a marked call waiting inside its frame that runs out of
fuel, with what follows it, goes on from the world's response: a response
that finishes the call gives its results, leaves the frame and goes on; a
callback runs out of fuel; or a callback returns, and the exchange goes on at
the values it returned, or has no fuel left for it. -/
theorem framedCall_exh_inv {n : Nat} {name : Name} {ts : List d.Ty} {as : List (List Attr)}
    {slots : List (Option (DVal d))} {rs : List d.Ty} {phase : CallBoundary d} {s s₁ : TraceState N w}
    {k : Result (List (DVal d) × Nat) → BodyResult d (TraceM (Step A) (TraceState N w))}
    (hk : k .fuelExhausted = pure .fuelExhausted) {mt : List (Step A)}
    (h : (framedCall respond M n name ts as slots rs phase >>= k).run s (.ok (.ok .fuelExhausted, mt, s₁))) :
    (∃ vs t s₂ ws t' s₃ mt', respond M name ts (requestedResults rs slots) phase s (.ok (.finish vs, t, s₂)) ∧
      vs.map (·.1) = requestedResults rs slots ∧
      leaveResults (m := TraceM (Step A) (TraceState N w)) as slots (fillSlots slots vs) s₂ (.ok (ws, t', s₃)) ∧
      (k (.ret (ws, n))).run { s₃ with mem := s₃.mem.exit } (.ok (.ok .fuelExhausted, mt', s₁)) ∧
      mt = t ++ t' ++ mt') ∨
    (∃ g vs t s₂ t' s₃, respond M name ts (requestedResults rs slots) phase s (.ok (.invoke g vs, t, s₂)) ∧
      (enter respond M n g vs).run s₂ (.ok (.ok .fuelExhausted, t', s₃)) ∧ mt = t ++ t') ∨
    (∃ g vs t s₂ ret j t' s₃, respond M name ts (requestedResults rs slots) phase s (.ok (.invoke g vs, t, s₂)) ∧
      (enter respond M n g vs).run s₂ (.ok (.ok (.ret (ret, j)), t', s₃)) ∧
      (n = 0 ∨ ∃ m mt', n = m + 1 ∧
        (framedCall respond M (min j m) name ts as slots rs (.returned ret) >>= k).run s₃
          (.ok (.ok .fuelExhausted, mt', s₁)) ∧ mt = t ++ t' ++ mt')) := by
  rcases (TraceM.run_except_bind _ _ _ _).1 h with
    ⟨a, t, s', e', hf, hk', he⟩ | ⟨_, _, _, -, he⟩ | ⟨_, _, -, he⟩
  rotate_left
  · cases he
  · cases he
  obtain ⟨e₀, hx, he₀⟩ := hf
  rcases e₀ with ⟨_, _⟩ | ⟨y₀, t₀, s₀⟩
  · cases he₀
  simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at he₀
  obtain ⟨rfl, rfl, rfl⟩ := he₀
  rw [exchange.eq_def, bind_assoc] at hx
  rcases (TraceM.run_lift_bind _ _ _ _).1 hx with ⟨r, t₁, s₂, e₁, hr, hx, he₁⟩ | ⟨_, _, -, he₁⟩
  rotate_left
  · cases he₁
  cases r with
  | finish vs =>
    rw [pure_bind] at hx
    simp only [leaveCall] at hx
    split at hx
    · next hty =>
      rcases (TraceM.run_lift_bind _ _ _ _).1 hx with ⟨ws, t₂, s₃, e₂, hl, hp, rfl⟩ | ⟨_, _, -, rfl⟩
      · cases (TraceM.run_except_pure _ _ _).1 hp
        simp only [TraceEnd.after, Except.ok.injEq, Prod.mk.injEq] at he₁
        obtain ⟨rfl, rfl, rfl⟩ := he₁
        rcases e' with ⟨_, _⟩ | ⟨y', t', s''⟩
        · cases he
        simp only [TraceEnd.after, Except.ok.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        exact .inl ⟨vs, t₁, s₂, ws, t₂, _, t', hr, hty, hl, hk', by simp⟩
      · cases he₁
    · cases (TraceM.run_liftExcept _ _ _).1 hx
      simp [TraceEnd.after, stuck] at he₁
  | invoke g vs =>
    simp only [bind_assoc] at hx
    rcases (TraceM.run_except_bind _ _ _ _).1 hx with
      ⟨b, t₂, s₃, e₂, hen, hr', rfl⟩ | ⟨_, _, _, -, rfl⟩ | ⟨_, _, -, rfl⟩
    rotate_left
    · simp [TraceEnd.after] at he₁
    · cases he₁
    cases b with
    | fuelExhausted =>
      rw [pure_bind] at hr'
      cases (TraceM.run_except_pure _ _ _).1 hr'
      simp only [TraceEnd.after, Except.ok.injEq, Prod.mk.injEq, List.append_nil] at he₁
      obtain ⟨rfl, rfl, rfl⟩ := he₁
      rw [hk] at hk'
      cases (TraceM.run_except_pure _ _ _).1 hk'
      simp only [TraceEnd.after, Except.ok.injEq, Prod.mk.injEq, List.append_nil, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      exact .inr (.inl ⟨g, vs, t₁, s₂, t₂, _, hr, hen, rfl⟩)
    | ret p =>
      obtain ⟨ret, j⟩ := p
      refine .inr (.inr ⟨g, vs, t₁, s₂, ret, j, t₂, s₃, hr, hen, ?_⟩)
      cases n with
      | zero => exact .inl rfl
      | succ m =>
        rcases e₂ with ⟨_, _⟩ | ⟨y₂, t₃, s₄⟩
        · cases he₁
        simp only [TraceEnd.after, Except.ok.injEq, Prod.mk.injEq] at he₁
        obtain ⟨rfl, rfl, rfl⟩ := he₁
        rcases e' with ⟨_, _⟩ | ⟨y', t', s''⟩
        · cases he
        simp only [TraceEnd.after, Except.ok.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        refine .inr ⟨m, t₃ ++ t', rfl, ?_, by simp [List.append_assoc]⟩
        refine (TraceM.run_except_bind _ _ _ _).2 (.inl ⟨a, t₃, _, _, ⟨.ok (.ok a, t₃, s₀), ?_, rfl⟩, hk', rfl⟩)
        change (exchange (respond M name ts (requestedResults rs slots)) (m + 1) (fun k _ => enter respond M k)
          (min j m) _ (.returned ret) >>= leaveCall name as slots rs).run s₃ _ at hr'
        rw [exchange_bound] at hr'
        exact hr'

end Koan.CallInteraction
