import Koan.Execution.CallbackDispatches
import Koan.Execution.ExternalCallPaths

/-!
# A marked declaration's call, from inside its frame

A call of a declaration that the module gives a marked signature gives its
results their slots, and then, in the declaration's own frame, hands the world
its arguments, exchanges with it, and gives the call's results from the
world's answer (`Func.extCallAwait`). The configurations of a run with
callbacks (`CCfg`) wait for the world's response inside that frame: what is
left of the call from there is the exchange, the results the call gives from
its answer (`leaveCall`), and the frame left (`leaveFrame`).

Each path of what is left, after the slots and the arguments that the frame
gives, is a path of the whole call (`dispatch_framed`), and each path of the
whole call goes so, or hits UB at a slot or an argument
(`dispatch_marked_inv`).
-/

namespace Koan.CallInteraction

open Memory

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  {A N : Type} [DecidableEq N] {w : N → Nat} [DialectDenote d (TraceM (Step A) (TraceState N w))]

/-- A computation with its frame left: each of its ends, in the caller's
frame. -/
def leaveFrame {α : Type} (x : ExceptT Stuck (TraceM (Step A) (TraceState N w)) α) :
    ExceptT Stuck (TraceM (Step A) (TraceState N w)) α :=
  ExceptT.mk fun s e => ∃ e', x.run s e' ∧
    e = e'.map fun r => (r.1, r.2.1, ({ r.2.2 with mem := r.2.2.mem.exit } : TraceState N w))

/-- What a call of the marked declaration `name` with the result types `rs`,
whose results have the attributes `as` and the slots `slots`, gives from the
world's answer: the results, from the slots and the values that the world
gives for the others, when those are of the types the call asks for. -/
def leaveCall (name : Name) (as : List (List Attr)) (slots : List (Option (DVal d))) (rs : List d.Ty) :
    Result (List (DVal d) × Nat) → BodyResult d (TraceM (Step A) (TraceState N w))
  | .fuelExhausted => pure .fuelExhausted
  | .ret (vs, k) =>
    if vs.map (·.1) = requestedResults rs slots then do
      let ws ← ExceptT.lift (leaveResults (m := TraceM (Step A) (TraceState N w)) as slots (fillSlots slots vs))
      pure (.ret (ws, k))
    else liftExcept (stuck s!"@{name} gives values of types other than its call's result types")

/-- More fuel lets a computation return with as many more steps left, with
its frame left too. -/
theorem Up.leaveFrame {V : Type} {j : Nat} {x y : Budget (Step A) (TraceState N w) (Result (V × Nat))}
    (h : Up j x y) : Up j (leaveFrame x) (leaveFrame y) := by
  intro s e ⟨e', hx, he⟩ done
  subst he
  exact ⟨_, h _ _ hx done.of_exit, TraceEnd.addLeft_exit _ _⟩

omit [DialectCall d] [DecidableEq N] in
/-- More fuel lets the results a marked call gives return with as many more
steps left. -/
theorem leaveCall_up (j : Nat) (name : Name) (as : List (List Attr)) (slots : List (Option (DVal d)))
    (rs : List d.Ty) (vs : List (DVal d)) (k : Nat) :
    Up j (leaveCall (A := A) (N := N) (w := w) name as slots rs (.ret (vs, k)))
      (leaveCall name as slots rs (.ret (vs, k + j))) := by
  simp only [leaveCall]
  split
  · exact Up.bind fun _ => Up.ret _ _ _
  · exact Up.stuck _ _ _

variable (respond : Respond d (TraceM (Step A) (TraceState N w))) (M : Module d)

/-- The world's rule at a declaration of the interpreter with callbacks: an
exchange with the world from the call's arguments. -/
abbrev worldRule : ExtRule d (Step A) N w := fun mod name params args results fuel enter =>
  exchange (respond mod name params results) fuel enter fuel (Nat.le_refl _) (.invoke args)

/-- What is left of a marked declaration's call, inside its frame, at the
phase `phase` of its exchange with the world. -/
def framedCall (n : Nat) (name : Name) (ts : List d.Ty) (as : List (List Attr))
    (slots : List (Option (DVal d))) (rs : List d.Ty) (phase : CallBoundary d) :
    BodyResult d (TraceM (Step A) (TraceState N w)) :=
  leaveFrame (exchange (respond M name ts (requestedResults rs slots)) n (fun k _ => enter respond M k) n
    (Nat.le_refl _) phase >>= leaveCall name as slots rs)

/-- More fuel lets what is left of a marked call inside its frame return
with as many more steps left. -/
theorem framedCall_up (j n : Nat) (name : Name) (ts : List d.Ty) (as : List (List Attr))
    (slots : List (Option (DVal d))) (rs : List d.Ty) (phase : CallBoundary d) :
    Up j (framedCall respond M n name ts as slots rs phase)
      (framedCall respond M (n + j) name ts as slots rs phase) :=
  Up.leaveFrame (Up.bindResult (exchange_up j _ (enter respond M) n
      (fun k _ _ _ => Up.callWith fun g env os => runOps_up j respond M k g env os) n (Nat.le_refl _) phase)
    (fun vs k => leaveCall_up j name as slots rs vs k) rfl)

/-- A call of a declaration that the module gives a marked signature runs
the declaration's frame around the exchange with the world. -/
theorem dispatch_marked {n : Nat} {sym : Name} {ts : List d.Ty} {vs : List (DVal d)} {rs : List d.Ty}
    {site : List (List Attr)}
    {e : Extern d} (hg : M.func? sym = none) (hd : M.declares sym ts rs = true)
    (he : M.externAt? sym ts rs site = some e) :
    dispatch respond M n sym ts vs rs site =
      Func.extCallAwait M (worldRule respond) e rs ts vs n (fun k _ => enter respond M k) := by
  simp only [dispatch, hg, hd, ite_true]
  unfold CallInteraction.interactCall
  simp only [he]

/-- Leaving the frame after a trace leaves it after the trace too. -/
theorem map_exit_after {α : Type} (t : List (Step A)) (e : TraceEnd (Step A) (TraceState N w) α) :
    (e.after t).map (fun r => (r.1, r.2.1, ({ r.2.2 with mem := r.2.2.mem.exit } : TraceState N w))) =
      TraceEnd.after t (e.map fun r => (r.1, r.2.1, ({ r.2.2 with mem := r.2.2.mem.exit } : TraceState N w))) := by
  rcases e with ⟨_, _⟩ | ⟨_, _, _⟩ <;> rfl

/-- Each path of what is left of a marked declaration's call inside its
frame, after the slots and the arguments that the frame gives, is a path of
the whole call. -/
theorem dispatch_framed {n : Nat} {sym : Name} {ts : List d.Ty} {vs : List (DVal d)} {rs : List d.Ty}
    {site : List (List Attr)}
    {e : Extern d} (hg : M.func? sym = none) (hd : M.declares sym ts rs = true)
    (he : M.externAt? sym ts rs site = some e) (hm : e.marked = true) {s s₁ s₂ : TraceState N w}
    {slots : List (Option (DVal d))} {t₁ t₂ : List (Step A)} {args' : List (DVal d)}
    (hs : resultSlots (m := TraceM (Step A) (TraceState N w)) (padAttrs rs.length e.resultAttrs) rs s
      (.ok (slots, t₁, s₁)))
    (ha : enterArgs (m := TraceM (Step A) (TraceState N w)) (Func.paramAttrsAll e.func) vs
      { s₁ with mem := s₁.mem.enter } (.ok (args', t₂, s₂)))
    {E : CompletedEnd d (Step A) (TraceState N w)}
    (hx : (framedCall respond M n sym ts (padAttrs rs.length e.resultAttrs) slots rs
      (.invoke (hiddenSlots slots ++ args'))).run s₂ E) :
    (dispatch respond M n sym ts vs rs site).run s (E.after (t₁ ++ t₂)) := by
  rw [dispatch_marked respond M hg hd he]
  obtain ⟨E₀, hx, rfl⟩ := hx
  rw [← Module.externAt?_name he] at hx
  have hpath : ∀ {e' : CompletedEnd d (Step A) (TraceState N w)}, (exchange (respond M e.name ts
      (requestedResults rs slots)) n (fun k _ => enter respond M k) n (Nat.le_refl _)
      (.invoke (hiddenSlots slots ++ args'))).run s₂ e' → (∀ p t s', e' ≠ .ok (.ok (.ret p), t, s')) →
      E₀ = e' → (Func.extCallAwait M (worldRule respond) e rs ts vs n (fun k _ => enter respond M k)).run s
          (TraceEnd.after (t₁ ++ t₂)
            (E₀.map fun r => (r.1, r.2.1, ({ r.2.2 with mem := r.2.2.mem.exit } : TraceState N w)))) :=
      fun hx' hne hE => by
    have := (Func.extCallAwait_iff hm).2 (Func.ExtCallPath.answer (apply := worldRule respond) hs ha hx' hne)
    rw [hE, ← TraceEnd.after_after, ← map_exit_after]
    exact this
  rcases (TraceM.run_except_bind _ _ _ _).1 hx with
    ⟨r, t₃, s₃, e₄, hr, hl, rfl⟩ | ⟨er, t₃, s₃, hr, rfl⟩ | ⟨er, t₃, hr, rfl⟩
  · cases r with
    | fuelExhausted =>
      cases (TraceM.run_except_pure _ _ _).1 hl
      exact hpath hr (fun _ _ _ h => nomatch h) (by simp [TraceEnd.after])
    | ret p =>
      obtain ⟨ws, k⟩ := p
      simp only [leaveCall] at hl
      split at hl
      · next hty =>
        rcases (TraceM.run_lift_bind _ _ _ _).1 hl with ⟨ys, t₄, s₄, e₅, hl', hp, rfl⟩ | ⟨r, t₄, hl', rfl⟩
        · cases (TraceM.run_except_pure _ _ _).1 hp
          have := (Func.extCallAwait_iff hm).2 (Func.ExtCallPath.ret (apply := worldRule respond) hs ha hr hty hl')
          simpa [TraceEnd.after, Except.map, List.append_assoc] using this
        · have := (Func.extCallAwait_iff hm).2 (Func.ExtCallPath.leaveUB (apply := worldRule respond) hs ha hr hty hl')
          simpa [TraceEnd.after, Except.map, List.append_assoc] using this
      · next hty =>
        cases (TraceM.run_liftExcept _ _ _).1 hl
        have := (Func.extCallAwait_iff hm).2 (Func.ExtCallPath.mistyped (apply := worldRule respond) hs ha hr hty)
        simpa [TraceEnd.after, Except.map, List.append_assoc] using this
  · exact hpath hr (fun _ _ _ h => nomatch h) rfl
  · exact hpath hr (fun _ _ _ h => nomatch h) rfl

/-- And so, with what the caller does next. -/
theorem dispatch_framed_bind {n : Nat} {sym : Name} {ts : List d.Ty} {vs : List (DVal d)} {rs : List d.Ty}
    {site : List (List Attr)}
    {e : Extern d} (hg : M.func? sym = none) (hd : M.declares sym ts rs = true)
    (he : M.externAt? sym ts rs site = some e) (hm : e.marked = true) {s s₁ s₂ : TraceState N w}
    {slots : List (Option (DVal d))} {t₁ t₂ : List (Step A)} {args' : List (DVal d)}
    (hs : resultSlots (m := TraceM (Step A) (TraceState N w)) (padAttrs rs.length e.resultAttrs) rs s
      (.ok (slots, t₁, s₁)))
    (ha : enterArgs (m := TraceM (Step A) (TraceState N w)) (Func.paramAttrsAll e.func) vs
      { s₁ with mem := s₁.mem.enter } (.ok (args', t₂, s₂)))
    {k : Result (List (DVal d) × Nat) → BodyResult d (TraceM (Step A) (TraceState N w))}
    {E : CompletedEnd d (Step A) (TraceState N w)}
    (hx : (framedCall respond M n sym ts (padAttrs rs.length e.resultAttrs) slots rs
      (.invoke (hiddenSlots slots ++ args')) >>= k).run s₂ E) :
    (dispatch respond M n sym ts vs rs site >>= k).run s (E.after (t₁ ++ t₂)) := by
  rcases (TraceM.run_except_bind _ _ _ _).1 hx with
    ⟨a, t, s', e', hf, hk, rfl⟩ | ⟨er, t, s', hf, rfl⟩ | ⟨r, t, hf, rfl⟩
  · have hd' := dispatch_framed respond M hg hd he hm hs ha hf
    simp only [TraceEnd.after] at hd'
    exact (TraceM.run_except_bind _ _ _ _).2 (.inl ⟨a, _, s', e', hd', hk, TraceEnd.after_after _ _ _⟩)
  · have hd' := dispatch_framed respond M hg hd he hm hs ha hf
    simp only [TraceEnd.after] at hd'
    exact (TraceM.run_except_bind _ _ _ _).2 (.inr (.inl ⟨er, _, s', hd', rfl⟩))
  · have hd' := dispatch_framed respond M hg hd he hm hs ha hf
    simp only [TraceEnd.after] at hd'
    exact (TraceM.run_except_bind _ _ _ _).2 (.inr (.inr ⟨r, _, hd', rfl⟩))

/-- Each path of a marked declaration's call hits UB where a result gets
its slot or the declaration receives its arguments, or goes on inside the
frame after them. -/
theorem dispatch_marked_inv {n : Nat} {sym : Name} {ts : List d.Ty} {vs : List (DVal d)} {rs : List d.Ty}
    {site : List (List Attr)}
    {e : Extern d} (hg : M.func? sym = none) (hd : M.declares sym ts rs = true)
    (he : M.externAt? sym ts rs site = some e) (hm : e.marked = true) {s : TraceState N w}
    {E : CompletedEnd d (Step A) (TraceState N w)} (h : (dispatch respond M n sym ts vs rs site).run s E) :
    (∃ r t, E = .error (r, t)) ∨ ∃ slots t₁ s₁ args' t₂ s₂ E',
      resultSlots (m := TraceM (Step A) (TraceState N w)) (padAttrs rs.length e.resultAttrs) rs s
        (.ok (slots, t₁, s₁)) ∧
      enterArgs (m := TraceM (Step A) (TraceState N w)) (Func.paramAttrsAll e.func) vs
        { s₁ with mem := s₁.mem.enter } (.ok (args', t₂, s₂)) ∧
      (framedCall respond M n sym ts (padAttrs rs.length e.resultAttrs) slots rs
        (.invoke (hiddenSlots slots ++ args'))).run s₂ E' ∧ E = E'.after (t₁ ++ t₂) := by
  rw [dispatch_marked respond M hg hd he] at h
  have hname := Module.externAt?_name he
  subst hname
  cases (Func.extCallAwait_iff hm).1 h with
  | slotUB => exact .inl ⟨_, _, rfl⟩
  | enterUB => exact .inl ⟨_, _, rfl⟩
  | @answer slots t₁ s₁ args' t₂ s₂ e' hs ha hx hne =>
    refine .inr ⟨slots, t₁, s₁, args', t₂, s₂, _, hs, ha, ⟨e', ?_, rfl⟩, ?_⟩
    · rcases e' with ⟨r, t⟩ | ⟨y, t, s'⟩
      · exact (TraceM.run_except_bind _ _ _ _).2 (.inr (.inr ⟨r, t, hx, rfl⟩))
      · rcases y with er | r
        · exact (TraceM.run_except_bind _ _ _ _).2 (.inr (.inl ⟨er, t, s', hx, rfl⟩))
        · cases r with
          | fuelExhausted =>
            exact (TraceM.run_except_bind _ _ _ _).2 (.inl ⟨.fuelExhausted, t, s', _, hx,
              (TraceM.run_except_pure _ _ _).2 rfl, by simp [TraceEnd.after]⟩)
          | ret p => exact absurd rfl (hne p t s')
    · rw [map_exit_after, TraceEnd.after_after]
  | @mistyped slots t₁ s₁ args' t₂ s₂ ws k t₃ s₃ hs ha hx hty =>
    let msg := s!"@{e.name} gives values of types other than its call's result types"
    refine .inr ⟨slots, t₁, s₁, args', t₂, s₂, .ok (stuck msg, t₃, { s₃ with mem := s₃.mem.exit }), hs, ha,
      ⟨.ok (stuck msg, t₃, s₃), ?_, rfl⟩, by simp [TraceEnd.after, List.append_assoc, msg]⟩
    refine (TraceM.run_except_bind _ _ _ _).2 (.inl ⟨.ret (ws, k), t₃, s₃, .ok (stuck msg, [], s₃), hx, ?_,
      by simp [TraceEnd.after]⟩)
    simp only [leaveCall, hty, ite_false]
    exact (TraceM.run_liftExcept _ _ _).2 rfl
  | @leaveUB slots t₁ s₁ args' t₂ s₂ ws k t₃ s₃ r t hs ha hx hty hl =>
    refine .inr ⟨slots, t₁, s₁, args', t₂, s₂, .error (r, t₃ ++ t), hs, ha, ⟨.error (r, t₃ ++ t), ?_, rfl⟩,
      by simp [TraceEnd.after, List.append_assoc]⟩
    refine (TraceM.run_except_bind _ _ _ _).2 (.inl ⟨.ret (ws, k), t₃, s₃, .error (r, t), hx, ?_,
      by simp [TraceEnd.after]⟩)
    simp only [leaveCall, hty, ite_true]
    exact (TraceM.run_lift_bind _ _ _ _).2 (.inr ⟨r, t, hl, rfl⟩)
  | @ret slots t₁ s₁ args' t₂ s₂ ws k t₃ s₃ ys t₄ s₄ hs ha hx hty hl =>
    refine .inr ⟨slots, t₁, s₁, args', t₂, s₂, .ok (.ok (.ret (ys, k)), t₃ ++ t₄, { s₄ with mem := s₄.mem.exit }),
      hs, ha, ⟨.ok (.ok (.ret (ys, k)), t₃ ++ t₄, s₄), ?_, rfl⟩, by simp [TraceEnd.after, List.append_assoc]⟩
    refine (TraceM.run_except_bind _ _ _ _).2 (.inl ⟨.ret (ws, k), t₃, s₃, .ok (.ok (.ret (ys, k)), t₄, s₄), hx,
      ?_, by simp [TraceEnd.after]⟩)
    simp only [leaveCall, hty, ite_true]
    exact (TraceM.run_lift_bind _ _ _ _).2 (.inl ⟨ys, t₄, s₄, _, hl, (TraceM.run_except_pure _ _ _).2 rfl,
      by simp [TraceEnd.after]⟩)

/-- And so with what the caller does next: a path that hits no UB goes on
inside the frame. -/
theorem dispatch_marked_bind_inv {n : Nat} {sym : Name} {ts : List d.Ty} {vs : List (DVal d)}
    {rs : List d.Ty} {site : List (List Attr)} {e : Extern d} (hg : M.func? sym = none) (hd : M.declares sym ts rs = true)
    (he : M.externAt? sym ts rs site = some e) (hm : e.marked = true) {s : TraceState N w}
    {k : Result (List (DVal d) × Nat) → BodyResult d (TraceM (Step A) (TraceState N w))}
    {E : CompletedEnd d (Step A) (TraceState N w)} (h : (dispatch respond M n sym ts vs rs site >>= k).run s E)
    (hne : ∀ r t, E ≠ .error (r, t)) :
    ∃ slots t₁ s₁ args' t₂ s₂ E',
      resultSlots (m := TraceM (Step A) (TraceState N w)) (padAttrs rs.length e.resultAttrs) rs s
        (.ok (slots, t₁, s₁)) ∧
      enterArgs (m := TraceM (Step A) (TraceState N w)) (Func.paramAttrsAll e.func) vs
        { s₁ with mem := s₁.mem.enter } (.ok (args', t₂, s₂)) ∧
      (framedCall respond M n sym ts (padAttrs rs.length e.resultAttrs) slots rs
        (.invoke (hiddenSlots slots ++ args')) >>= k).run s₂ E' ∧ E = E'.after (t₁ ++ t₂) := by
  rcases (TraceM.run_except_bind _ _ _ _).1 h with
    ⟨a, t, s', e', hx, hk, rfl⟩ | ⟨er, t, s', hx, rfl⟩ | ⟨r, t, -, rfl⟩
  · rcases dispatch_marked_inv respond M hg hd he hm hx with ⟨_, _, he'⟩ | ⟨slots, t₁, s₁, args', t₂, s₂, E', hs,
      ha, hf, he'⟩
    · cases he'
    rcases E' with ⟨_, _⟩ | ⟨y, t', s''⟩
    · cases he'
    simp only [TraceEnd.after, Except.ok.injEq, Prod.mk.injEq] at he'
    obtain ⟨rfl, rfl, rfl⟩ := he'
    exact ⟨slots, t₁, s₁, args', t₂, s₂, e'.after t', hs, ha,
      (TraceM.run_except_bind _ _ _ _).2 (.inl ⟨a, t', _, e', hf, hk, rfl⟩), by
        rw [TraceEnd.after_after, List.append_assoc]⟩
  · rcases dispatch_marked_inv respond M hg hd he hm hx with ⟨_, _, he'⟩ | ⟨slots, t₁, s₁, args', t₂, s₂, E', hs,
      ha, hf, he'⟩
    · cases he'
    rcases E' with ⟨_, _⟩ | ⟨y, t', s''⟩
    · cases he'
    simp only [TraceEnd.after, Except.ok.injEq, Prod.mk.injEq] at he'
    obtain ⟨rfl, rfl, rfl⟩ := he'
    exact ⟨slots, t₁, s₁, args', t₂, s₂, .ok (.error er, t', _), hs, ha,
      (TraceM.run_except_bind _ _ _ _).2 (.inr (.inl ⟨er, t', _, hf, rfl⟩)), by simp [TraceEnd.after]⟩
  · exact absurd rfl (hne r t)

end Koan.CallInteraction
