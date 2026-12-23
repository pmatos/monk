import Koan.Execution.CallbackInstructions
import Koan.Execution.CallbackRuns
import Koan.Execution.TraceFinite
import Koan.Execution.TraceHookSteps

/-!
# The pace of a callback run

Let every path of every op, of every rule that picks a callee, and of every
response of the world to a call's arguments show exactly one step, and
every response to a callback's return none (`OneStep`), as the marked runs
of `Koan.Execution.CallbackRuns` do (`CallbackWorld.marked_oneStep`). Then a run with `n` steps of fuel that
returns with `k` left, after a marked trace of `m` steps, has `k + m ≤ n`
(`program_paced`): each step it shows took a step of fuel. A request's step
is shown by the world's response to the call's arguments, and the call's op
pays for it. The proof follows the program point by point
(`Koan.Execution.CallbackInstructions`), by strong induction on the budget,
and through each exchange with the world by strong induction on its own
budget (`exchange_paced`); a marked declaration's frame shows no step of its
own (`Paced.interactCall`).
-/

namespace Koan.CallInteraction

open Memory

section

variable {A σ α V : Type}

/-- A return that leaves `k` steps after the marked trace `t` has
`k + ticks t ≤ n`. Other ways of ending are not constrained. -/
def RetLe (n : Nat) : TraceEnd (Step A) σ (Except Stuck (Result (V × Nat))) → Prop
  | .ok (.ok (.ret (_, k)), t, _) => k + Step.ticks t ≤ n
  | _ => True

theorem RetLe.mono {n n' : Nat} (h : n ≤ n') :
    ∀ {e : TraceEnd (Step A) σ (Except Stuck (Result (V × Nat)))}, RetLe n e → RetLe n' e
  | .ok (.ok (.ret _), _, _), he => Nat.le_trans he h
  | .ok (.ok .fuelExhausted, _, _), _ | .ok (.error _, _, _), _ | .error _, _ => trivial

/-- A paced return after a trace of at most `c` steps is paced with `c`
more. -/
theorem RetLe.after {m c : Nat} {t : List (Step A)} (ht : Step.ticks t ≤ c) :
    ∀ {e : TraceEnd (Step A) σ (Except Stuck (Result (V × Nat)))}, RetLe m e → RetLe (m + c) (e.after t)
  | .ok (.ok (.ret _), t', _), he => by
    simp only [RetLe, TraceEnd.after, Step.ticks_append] at he ⊢
    omega
  | .ok (.ok .fuelExhausted, _, _), _ | .ok (.error _, _, _), _ | .error _, _ => trivial

theorem RetLe.map {n : Nat} (h : σ → σ) :
    ∀ {e : TraceEnd (Step A) σ (Except Stuck (Result (V × Nat)))}, RetLe n e →
      RetLe n (e.map fun p => (p.1, p.2.1, h p.2.2))
  | .ok (.ok (.ret _), _, _), he => he
  | .ok (.ok .fuelExhausted, _, _), _ | .ok (.error _, _, _), _ | .error _, _ => trivial

/-- Only a way of ending that is not stuck has to be paced. -/
theorem RetLe.of_notStuck {n : Nat} :
    ∀ {e : TraceEnd (Step A) σ (Except Stuck (Result (V × Nat)))}, (e.NotStuck → RetLe n e) → RetLe n e
  | .ok (.ok (.ret _), _, _), h => h (TraceEnd.notStuck_ok _ _ _)
  | .ok (.ok .fuelExhausted, _, _), _ | .ok (.error _, _, _), _ | .error _, _ => trivial

/-- Every return of `x` is paced from `n` steps. -/
def Paced (n : Nat) (x : Budget (Step A) σ (Result (V × Nat))) : Prop :=
  ∀ s e, x.run s e → RetLe n e

namespace Paced

theorem mono {n n' : Nat} {x : Budget (Step A) σ (Result (V × Nat))} (h : n ≤ n') (hx : Paced n x) :
    Paced n' x :=
  fun s e he => (hx s e he).mono h

theorem ret {n k : Nat} (v : V) (h : k ≤ n) :
    Paced n (pure (.ret (v, k)) : Budget (Step A) σ (Result (V × Nat))) := by
  intro s e he
  cases (TraceM.run_except_pure _ _ _).1 he
  simpa [RetLe, Step.ticks] using h

theorem exhausted (n : Nat) : Paced n (pure .fuelExhausted : Budget (Step A) σ (Result (V × Nat))) := by
  intro s e he
  cases (TraceM.run_except_pure _ _ _).1 he
  trivial

theorem stuck (n : Nat) (er : Stuck) :
    Paced n (liftExcept (.error er) : Budget (Step A) σ (Result (V × Nat))) := by
  intro s e he
  cases (TraceM.run_liftExcept _ _ _).1 he
  trivial

/-- A prefix that shows no step and goes on by paced runs is paced. -/
theorem liftExcept_bind {n : Nat} (x : Except Stuck α) {f : α → Budget (Step A) σ (Result (V × Nat))}
    (hf : ∀ a, Paced n (f a)) : Paced n (liftExcept x >>= f) := by
  intro s e he
  rcases (TraceM.run_except_bind _ _ _ _).1 he with
    ⟨a, t, s', e', hx, hf', rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
  · cases x with
    | error _ => cases (TraceM.run_liftExcept _ _ _).1 hx
    | ok b =>
      cases (TraceM.run_liftExcept _ _ _).1 hx
      rw [TraceEnd.after_nil]
      exact hf _ _ _ hf'
  · trivial
  · trivial

/-- An action of at most `c` steps, then paced runs from `m`, is paced from
`m + c`. -/
theorem lift_bind {m c : Nat} (x : TraceM (Step A) σ α) {f : α → Budget (Step A) σ (Result (V × Nat))}
    (hx : ∀ s a t s', x s (.ok (a, t, s')) → Step.ticks t ≤ c) (hf : ∀ a, Paced m (f a)) :
    Paced (m + c) (ExceptT.lift x >>= f) := by
  intro s e he
  rcases (TraceM.run_lift_bind _ _ _ _).1 he with ⟨a, t, s', e', hx', hf', rfl⟩ | ⟨_, _, _, rfl⟩
  · exact (hf a _ _ hf').after (hx _ _ _ _ hx')
  · trivial

theorem bindResult {n : Nat} {x : Budget (Step A) σ (Result (α × Nat))}
    {f : Result (α × Nat) → Budget (Step A) σ (Result (V × Nat))}
    (hx : Paced n x) (hf : ∀ v k, k ≤ n → Paced k (f (.ret (v, k))))
    (exh : f .fuelExhausted = pure .fuelExhausted) : Paced n (x >>= f) := by
  intro s e he
  rcases (TraceM.run_except_bind _ _ _ _).1 he with
    ⟨a, t, s', e', hx', hf', rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
  · cases a with
    | ret p =>
      obtain ⟨v, k⟩ := p
      have hk : k + Step.ticks t ≤ n := hx _ _ hx'
      exact ((hf v k (by omega) _ _ hf').after (Nat.le_refl _)).mono (by omega)
    | fuelExhausted =>
      rw [exh] at hf'
      cases (TraceM.run_except_pure _ _ _).1 hf'
      trivial
  · trivial
  · trivial

variable {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem]

theorem frame {n : Nat} {x : Budget (Step A) (TraceState Mem unit) (Result (V × Nat))} (hx : Paced n x) :
    Paced n (inFrame x) := by
  intro s e he
  obtain ⟨er, hr, rfl⟩ := (TraceM.run_inFrame _ _ _).1 he
  exact (hx _ _ hr).map (fun s => { s with mem := s.mem.exit })

theorem tail {n : Nat} {x : Budget (Step A) (TraceState Mem unit) (Result (V × Nat))} (hx : Paced n x) :
    Paced n (inTail x) := by
  intro s e he
  exact hx _ _ ((TraceM.run_inTail _ _ _).1 he)

theorem callWith {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d]
    [DialectDenote d (TraceM (Step A) (TraceState Mem unit))]
    (hooks : HooksNoStep A (TraceState Mem unit) d) {n : Nat}
    {run : Func d → Env d → List (Operation d) →
      Budget (Step A) (TraceState Mem unit) (Result (List (DVal d) × Nat))}
    (h : ∀ g env os, Paced n (run g env os)) {g : Func d} {args : List (DVal d)} :
    Paced n (Func.callWith run g args) := by
  have hp := HooksNoStep.places hooks
  have none : ∀ {α : Type} {x : TraceM (Step A) (TraceState Mem unit) α}, NoStep x →
      ∀ s a t s', x s (.ok (a, t, s')) → Step.ticks t ≤ 0 :=
    fun hx s _ _ _ h => Nat.le_of_eq (hx s _ h)
  cases hen : g.enter args with
  | ok p =>
    obtain ⟨body, genv⟩ := p
    rw [Func.callWith_ok hen, Func.callBody]
    exact lift_bind (c := 0) _ (none (hp.1 _ _)) fun _ => frame (lift_bind (c := 0) _
      (none (hp.2.1 _ _)) fun _ => bindResult (h _ _ _)
        (fun _ k _ => lift_bind (c := 0) _ (none (hp.2.2 _ _ _)) fun _ => ret _ (Nat.le_refl k)) rfl)
  | error st => rw [Func.callWith_error hen]; exact stuck n st

/-- A tail call is paced from its budget when its callee's runs are, and
the hook that gives the callee its arguments shows no step. -/
theorem tailBody {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d]
    [DialectDenote d (TraceM (Step A) (TraceState Mem unit))]
    (hooks : HooksNoStep A (TraceState Mem unit) d) {n : Nat}
    {run : Func d → Env d → List (Operation d) →
      Budget (Step A) (TraceState Mem unit) (Result (List (DVal d) × Nat))}
    (h : ∀ g env os, Paced n (run g env os)) {g : Func d} {args : List (DVal d)}
    {body : List (Operation d)} :
    Paced n (Func.tailBody run g args body) := by
  have hp := HooksNoStep.places hooks
  rw [Func.tailBody]
  exact tail (lift_bind (c := 0) _ (fun s _ _ _ hx => Nat.le_of_eq (hp.2.1 _ _ s _ hx))
    fun _ => h _ _ _)

/-- An interactive call is paced from a budget when the world's rule is, on
every arguments and result types, and the hooks of a marked declaration's
frame show no step. -/
theorem interactCall {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d]
    [DialectDenote d (TraceM (Step A) (TraceState Mem unit))]
    (hooks : HooksNoStep A (TraceState Mem unit) d) {n : Nat}
    {apply : Module d → Name → List d.Ty → List (DVal d) → List d.Ty → (fuel : Nat) →
      ((k : Nat) → k ≤ fuel → Func d → List (DVal d) →
        BodyResult d (TraceM (Step A) (TraceState Mem unit))) →
      BodyResult d (TraceM (Step A) (TraceState Mem unit))}
    {M : Module d} {name : Name} {ts : List d.Ty} {args : List (DVal d)} {rs : List d.Ty}
    {site : List (List Attr)}
    {fuel : Nat} {enter : (k : Nat) → k ≤ fuel → Func d → List (DVal d) →
      BodyResult d (TraceM (Step A) (TraceState Mem unit))}
    (h : ∀ name args rs, Paced n (apply M name ts args rs fuel enter)) :
    Paced n (CallInteraction.interactCall apply M name ts args rs site fuel enter) := by
  have hp := HooksNoStep.places hooks
  have none : ∀ {α : Type} {x : TraceM (Step A) (TraceState Mem unit) α}, NoStep x →
      ∀ s a t s', x s (.ok (a, t, s')) → Step.ticks t ≤ 0 :=
    fun hx s _ _ _ h => Nat.le_of_eq (hx s _ h)
  unfold CallInteraction.interactCall
  split
  · next e _ =>
    unfold Func.extCallAwait
    split
    · refine lift_bind (c := 0) _ (none (hp.1 _ _)) fun _ => frame (lift_bind (c := 0) _
        (none (hp.2.1 _ _)) fun _ => bindResult (h _ _ _) (fun _ k hk => ?_) rfl)
      dsimp only
      split
      · exact lift_bind (c := 0) _ (none (hp.2.2 _ _ _)) fun _ => ret _ (Nat.le_refl k)
      · exact stuck _ _
    · exact h _ _ _
  · exact h _ _ _

end Paced

end

/-- The steps that a response of the world shows: the step of the
call at its arguments, none after a callback's return. -/
def _root_.Koan.CallBoundary.ticks {d : Dialect} [TyDenote d.Ty] : CallBoundary d → Nat
  | .invoke _ => 1
  | .returned _ => 0

section

variable {A σ : Type} {d : Dialect} [TyDenote d.Ty]

/-- Every return of an exchange with the world is paced from its budget and
the step its first response may show, when its responses are paced so and
the functions it calls back are paced from their budgets. -/
theorem exchange_paced (respond : CallBoundary d → TraceM (Step A) σ (CallResponse d))
    (hresp : ∀ phase s r t s', respond phase s (.ok (r, t, s')) → Step.ticks t ≤ phase.ticks)
    (enter : Nat → Func d → List (DVal d) → BodyResult d (TraceM (Step A) σ)) (limit : Nat)
    (ent : ∀ k, k ≤ limit → ∀ g vs, Paced k (enter k g vs)) :
    ∀ n, n ≤ limit → ∀ phase,
      Paced (n + phase.ticks) (exchange respond n (fun k _ => enter k) n (Nat.le_refl _) phase) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn phase
    rw [exchange.eq_def]
    refine Paced.lift_bind _ (fun s r t s' h => hresp _ _ _ _ _ h) (fun request => ?_)
    cases request with
    | finish vs => exact Paced.ret _ (Nat.le_refl _)
    | invoke target args =>
      apply Paced.bindResult (ent _ hn _ _)
      · intro vals k hk
        cases n with
        | zero => exact Paced.exhausted _
        | succ prev =>
          show Paced k (exchange respond (prev + 1) (fun k _ => enter k) (min k prev) _ (.returned vals))
          rw [exchange_bound]
          exact (ih (min k prev) (by omega) (by omega) _).mono (by simp only [CallBoundary.ticks]; omega)
      · rfl

end

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  {A N : Type} [DecidableEq N] {w : N → Nat} [DialectDenote d (TraceM (Step A) (TraceState N w))]
  (respond : Respond d (TraceM (Step A) (TraceState N w))) (M : Module d)

/-- Every path of every op and of every rule that picks a callee shows
exactly one step, every response of the world the steps of its phase. -/
structure OneStep : Prop where
  denote : ∀ (op : d.Op) (args : HVector toType (sig op)) s e,
    DialectDenote.denote (m := TraceM (Step A) (TraceState N w)) op args s e → Step.ticks e.trace = 1
  exit : ∀ (op : d.Op) (args : HVector toType (sig op)) s e,
    DialectDenote.exit (m := TraceM (Step A) (TraceState N w)) op args s e → Step.ticks e.trace = 1
  pick : ∀ (op : d.Op) (ok : Name → Bool) (args : HVector toType (sig op)) s e,
    DialectDenote.pick (m := TraceM (Step A) (TraceState N w)) op ok args s e → Step.ticks e.trace = 1
  respond : ∀ (mod : Module d) name ts rs (phase : CallBoundary d) s e,
    respond mod name ts rs phase s e → Step.ticks e.trace = phase.ticks

variable {respond M}

omit [DecidableEq d.Ty] [DialectCall d] [DecidableEq N] in
/-- A response that the world completes shows the steps of its phase. -/
theorem OneStep.response (hone : OneStep respond) {mod : Module d} {name : Name} {ts rs : List d.Ty}
    {phase : CallBoundary d} {s s' : TraceState N w} {r : CallResponse d} {t : List (Step A)}
    (h : respond mod name ts rs phase s (.ok (r, t, s'))) : Step.ticks t = phase.ticks :=
  hone.respond _ _ _ _ _ _ _ h

omit [DecidableEq N] in
/-- A call with `n` steps after its op's own shows, before its callee, as many
steps as it takes from `n`: one when a rule picks the callee, none when the
callee is fixed. -/
theorem OneStep.calls (hone : OneStep respond) {o : Operation d} {args : HVector toType (sig o.op)}
    {s s₁ : TraceState N w} {n k : Nat} {sym : Name} {ts : List d.Ty} {vals : HVector toType ts}
    {t : List (Step A)} (h : Func.TCallsAt M o args s n sym ts vals k t s₁) :
    k ≤ n ∧ k + Step.ticks t = n := by
  cases h with
  | fixed _ => simp [Step.ticks]
  | picked _ hs =>
    have := hone.pick _ _ _ _ _ hs
    simp only [TraceEnd.trace] at this
    omega

omit [DecidableEq N] in
/-- A tail call with `n` steps after its op's own shows, before its callee, as
many steps as it takes from `n`, as a call does. -/
theorem OneStep.tails (hone : OneStep respond) {f : Func d} {o : Operation d}
    {args : HVector toType (sig o.op)} {s s₁ : TraceState N w} {n k : Nat} {sym : Name}
    {ts : List d.Ty} {vals : HVector toType ts} {t : List (Step A)}
    (h : Func.TTailsAt M f o args s n sym ts vals k t s₁) : k ≤ n ∧ k + Step.ticks t = n := by
  cases h with
  | fixed _ => simp [Step.ticks]
  | picked _ hs =>
    have := hone.pick _ _ _ _ _ hs
    simp only [TraceEnd.trace] at this
    omega

variable (respond M)

/-- Every return of a program with callbacks is paced from its budget: it
leaves `k` steps after a marked trace of `m` steps, with `k + m ≤ n`. -/
theorem program_paced (hooks : HooksNoStep A (TraceState N w) d) (hone : OneStep respond)
    (n : Nat) : ∀ f env os, Paced n (program respond M n f env os) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have entered : ∀ k, k < n → ∀ g vs, Paced k (enter respond M k g vs) := fun k hk g vs =>
      Paced.callWith hooks fun _ _ _ => ih k hk _ _ _
    intro f env os s e he
    match n, os, he with
    | 0, _, he =>
      rw [program, Func.runOps] at he
      cases (TraceM.run_except_pure _ _ _).1 he
      trivial
    | n + 1, [], he =>
      rw [program, Func.runOps] at he
      cases (TraceM.run_liftExcept _ _ _).1 he
      trivial
    | n + 1, o :: os, he =>
      refine RetLe.of_notStuck fun hne => ?_
      cases (head_iff respond hne).1 he with
      | exitUB => trivial
      | ret _ _ _ _ _ hx _ =>
        have := hone.exit _ _ _ _ hx
        simp only [TraceEnd.trace] at this
        show n + Step.ticks _ ≤ n + 1
        omega
      | goto _ _ _ _ _ hx _ h =>
        have := hone.exit _ _ _ _ hx
        exact (ih n (by omega) _ _ _ _ _ h).after (Nat.le_of_eq this)
      | tail _ _ _ _ ht _ _ hen h =>
        obtain ⟨hk, hkt⟩ := hone.tails ht
        exact ((Paced.tailBody hooks (fun _ _ _ => ih _ (by omega) _ _ _) _ _ h).after
          (Nat.le_refl _)).mono (Nat.le_succ_of_le (Nat.le_of_eq hkt))
      | tailFault => trivial
      | tailExhausted => trivial
      | denoteUB => trivial
      | denote _ _ _ _ hx _ h =>
        have := hone.denote _ _ _ _ hx
        exact (ih n (by omega) _ _ _ _ _ h).after (Nat.le_of_eq this)
      | call _ _ _ _ hcall =>
        cases hcall with
        | @invoke name ts vals k t after out hc h =>
          obtain ⟨hk, hkt⟩ := hone.calls hc
          have hd : Paced (k + 1) (dispatch respond M k name ts vals.toDVals (returnTypes o.op) (siteAttrs o.op)) := by
            unfold dispatch
            split
            · exact (entered k (by omega) _ _).mono (by omega)
            · split
              · exact Paced.interactCall hooks fun _ _ _ =>
                  exchange_paced _ (fun phase s r t s' h => Nat.le_of_eq (hone.response h))
                    (enter respond M) k (fun k' hk' g vs => entered k' (by omega) g vs) k (Nat.le_refl _) _
              · exact Paced.stuck _ _
          have hr : ∀ v k', k' ≤ k + 1 →
              Paced k' (resume respond M k f env o os name (.ret (v, k'))) := by
            intro v k' _
            by_cases hty : v.map (·.1) = returnTypes o.op
            · simp only [resume, hty, ite_true]
              exact Paced.liftExcept_bind _ fun env' =>
                (ih (min k' k) (by omega) _ _ _).mono (Nat.min_le_left _ _)
            · simp only [resume, hty, ite_false]
              split <;> exact Paced.stuck _ _
          exact ((Paced.bindResult hd hr rfl _ _ h).after (Nat.le_refl _)).mono (by omega)
        | fault => trivial
        | exhausted => trivial

/-- Every return of an entered function is paced from its budget. -/
theorem enter_paced (hooks : HooksNoStep A (TraceState N w) d)
    (hone : OneStep respond) (n : Nat) (g : Func d) (vs : List (DVal d)) :
    Paced n (enter respond M n g vs) :=
  Paced.callWith hooks fun _ _ _ => program_paced respond M hooks hone n _ _ _

end Koan.CallInteraction

namespace Koan.CallbackWorld

open Memory CallInteraction

/-- A marked computation shows one step when it is charged one, none
otherwise. -/
theorem mark_ticks {A σ α : Type} {tick : Bool} {x : TraceM A σ α} {s : σ} {e : TraceEnd (Step A) σ α}
    (h : mark tick x s e) : Step.ticks e.trace = if tick then 1 else 0 := by
  cases tick with
  | true => exact TraceM.step_ticks h
  | false =>
    obtain ⟨e₀, -, rfl⟩ := h
    have h0 : ∀ l : List A, Step.ticks (l.flatMap fun a => [Step.act a]) = 0 := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih => simpa [Step.ticks] using ih
    rw [TraceEnd.trace_mapActs]
    exact h0 _

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d]
  [DialectEffects d] [DialectTrace d] [DialectValidation d]
  [TyRefinement d.Ty] [TyPointers d.Ty] {N : Type} [DecidableEq N]
  (lay : N → MemLayout) (names : Nat → N) (ρ : DialectEffects.Mem d → N) (items : RunItems)
  (surface : Surface d (DialectTrace.Event d) (DialectTrace.Answer d)) (access : Permissions d)

/-- The marked runs with callbacks are paced: each op and each request shows
one step, and a response to a callback's return none. -/
theorem marked_oneStep :
    letI := markedOps (d := d) lay ρ items
    OneStep (markedResponse lay names surface access) :=
  letI := markedOps (d := d) lay ρ items
  { denote := fun _ _ _ _ h => mark_ticks h
    exit := fun _ _ _ _ h => mark_ticks h
    pick := fun _ _ _ _ _ h => mark_ticks h
    respond := fun _ _ _ _ phase _ _ h => by
      have := mark_ticks h
      cases phase <;> exact this }

end Koan.CallbackWorld
