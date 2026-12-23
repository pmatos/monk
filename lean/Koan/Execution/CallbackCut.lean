import Koan.Execution.CallbackDispatches
import Koan.Execution.TraceObligations

/-!
# Cutting a callback run to a smaller budget

A path at a budget `j` larger is cut to the smaller budget (`CutEnd`) in one
of three ways: a return that left at least `j` steps returns with `j` fewer
left, UB is the same UB, or the path runs out of fuel after a prefix of its
marked trace. The third way has no side condition, so every path is also cut
to running out of fuel at once: `CutEnd` says how a cut path can end, not how
far it gets. Every path of a program with callbacks that is not stuck cuts
so, its exchanges with the world and a marked declaration's frame included
(`Cut`, `runOps_cut`, `enter_cut`, `interactCall_cut`). It is the converse of `Koan.Execution.CallbackBudget`, which
replays a path at a larger budget, and the proof follows it: by strong
induction on the budget, through every callback and the program operations
it runs.
-/

namespace Koan.CallInteraction

open Memory

variable {B σ α V : Type}

/-- The path `e` at a budget `j` larger, cut to the path `e'` at the smaller
budget: a return with `j` fewer steps left, the same UB, or running out of
fuel after a prefix of the marked trace of `e`. -/
def CutEnd (j : Nat) (e e' : TraceEnd B σ (Except Stuck (Result (V × Nat)))) : Prop :=
  (∃ v k t s, e = .ok (.ok (.ret (v, k + j)), t, s) ∧ e' = .ok (.ok (.ret (v, k)), t, s)) ∨
  (∃ r t, e = .error (r, t) ∧ e' = e) ∨
  ∃ t₀ s₀, t₀ <+: e.trace ∧ e' = .ok (.ok .fuelExhausted, t₀, s₀)

/-- Every path of `y` that is not stuck cuts, by `j` steps of fuel, to a path
of `x`. -/
def Cut (j : Nat) (x y : Budget B σ (Result (V × Nat))) : Prop :=
  ∀ s e, y.run s e → e.NotStuck → ∃ e', x.run s e' ∧ CutEnd j e e'

/-- A cut path stays cut after a trace before both. -/
theorem CutEnd.after {j : Nat} {e e' : TraceEnd B σ (Except Stuck (Result (V × Nat)))}
    (t : List B) (h : CutEnd j e e') : CutEnd j (e.after t) (e'.after t) := by
  rcases h with ⟨v, k, t', s, rfl, rfl⟩ | ⟨r, t', rfl, rfl⟩ | ⟨t₀, s₀, hp, rfl⟩
  · exact .inl ⟨v, k, t ++ t', s, rfl, rfl⟩
  · exact .inr (.inl ⟨r, t ++ t', rfl, rfl⟩)
  · exact .inr (.inr ⟨t ++ t₀, s₀, by rw [TraceEnd.trace_after]; exact (List.prefix_append_right_inj t).2 hp,
      rfl⟩)

/-- A path that runs out of fuel after a prefix of the marked trace before a
second part cuts every path of that second part. -/
theorem CutEnd.of_prefix {j : Nat} {t t₀ : List B} {s₀ : σ} (hp : t₀ <+: t)
    (e : TraceEnd B σ (Except Stuck (Result (V × Nat)))) :
    CutEnd j (e.after t) (.ok (.ok .fuelExhausted, t₀, s₀)) :=
  .inr (.inr ⟨t₀, s₀, by rw [TraceEnd.trace_after]; exact hp.trans (List.prefix_append _ _), rfl⟩)

/-- A cut path stays cut when both change their traced state alike. -/
theorem CutEnd.map {j : Nat} {e e' : TraceEnd B σ (Except Stuck (Result (V × Nat)))} (h : σ → σ)
    (hc : CutEnd j e e') :
    CutEnd j (e.map fun p => (p.1, p.2.1, h p.2.2)) (e'.map fun p => (p.1, p.2.1, h p.2.2)) := by
  rcases hc with ⟨v, k, t, s, rfl, rfl⟩ | ⟨r, t, rfl, rfl⟩ | ⟨t₀, s₀, hp, rfl⟩
  · exact .inl ⟨v, k, t, h s, rfl, rfl⟩
  · exact .inr (.inl ⟨r, t, rfl, rfl⟩)
  · refine .inr (.inr ⟨t₀, h s₀, ?_, rfl⟩)
    rcases e with ⟨r, t⟩ | ⟨y, t, s⟩ <;> exact hp

/-- A path that is not stuck once its traced state changes is not stuck
before. -/
theorem notStuck_of_map {e : TraceEnd B σ (Except Stuck α)} (h : σ → σ)
    (hn : TraceEnd.NotStuck (e.map fun p => (p.1, p.2.1, h p.2.2))) : e.NotStuck := by
  rintro er t s rfl
  exact hn er t (h s) rfl

namespace Cut

theorem ret (j k : Nat) (v : V) :
    Cut j (pure (.ret (v, k)) : Budget B σ (Result (V × Nat))) (pure (.ret (v, k + j))) := by
  intro s e h _
  cases (TraceM.run_except_pure _ _ _).1 h
  exact ⟨_, (TraceM.run_except_pure _ _ _).2 rfl, .inl ⟨v, k, [], s, rfl, rfl⟩⟩

theorem exhausted (j : Nat) (y : Budget B σ (Result (V × Nat))) : Cut j (pure .fuelExhausted) y :=
  fun s _ _ _ => ⟨_, (TraceM.run_except_pure _ _ _).2 rfl, .inr (.inr ⟨[], s, List.nil_prefix, rfl⟩)⟩

theorem stuck (j : Nat) (e e₁ : Stuck) :
    Cut j (liftExcept (.error e) : Budget B σ (Result (V × Nat))) (liftExcept (.error e₁)) := by
  intro s _ h hn
  cases (TraceM.run_liftExcept _ _ _).1 h
  exact (hn _ _ _ rfl).elim

theorem bind {j : Nat} {x : ExceptT Stuck (TraceM B σ) α} {f g : α → Budget B σ (Result (V × Nat))}
    (h : ∀ a, Cut j (f a) (g a)) : Cut j (x >>= f) (x >>= g) := by
  intro s e path hn
  rcases (TraceM.run_except_bind _ _ _ _).1 path with
    ⟨a, t, s', e₁, hx, hg, rfl⟩ | ⟨er, t, s', _, rfl⟩ | ⟨r, t, hx, rfl⟩
  · obtain ⟨e₂, hf, hc⟩ := h a _ _ hg hn.of_after
    exact ⟨_, (TraceM.run_except_bind _ _ _ _).2 (.inl ⟨a, t, s', e₂, hx, hf, rfl⟩), hc.after t⟩
  · exact (hn _ _ _ rfl).elim
  · exact ⟨_, (TraceM.run_except_bind _ _ _ _).2 (.inr (.inr ⟨r, t, hx, rfl⟩)),
      .inr (.inl ⟨r, t, rfl, rfl⟩)⟩

theorem bindResult {j : Nat} {x y : Budget B σ (Result (α × Nat))}
    {f g : Result (α × Nat) → Budget B σ (Result (V × Nat))}
    (h : Cut j x y) (ret : ∀ v k, Cut j (f (.ret (v, k))) (g (.ret (v, k + j))))
    (exh : f .fuelExhausted = pure .fuelExhausted) : Cut j (x >>= f) (y >>= g) := by
  intro s e path hn
  -- The prefix `x` runs out of fuel, so `x >>= f` does.
  have short : ∀ {t t₀ : List B} {s₀ : σ} (e₁ : TraceEnd B σ (Except Stuck (Result (V × Nat)))),
      x.run s (.ok (.ok .fuelExhausted, t₀, s₀)) → t₀ <+: t →
      ∃ e', (x >>= f).run s e' ∧ CutEnd j (e₁.after t) e' := fun {_ t₀ s₀} e₁ hx hp =>
    ⟨.ok (.ok .fuelExhausted, t₀, s₀), (TraceM.run_except_bind _ _ _ _).2 (.inl ⟨_, _, _, .ok (.ok .fuelExhausted, [], s₀), hx,
      by rw [exh]; exact (TraceM.run_except_pure _ _ _).2 rfl, by simp [TraceEnd.after]⟩),
      CutEnd.of_prefix hp e₁⟩
  rcases (TraceM.run_except_bind _ _ _ _).1 path with
    ⟨a, t, s', e₁, hy, hg, rfl⟩ | ⟨er, t, s', _, rfl⟩ | ⟨r, t, hy, rfl⟩
  · obtain ⟨e₀, hx, hc⟩ := h _ _ hy (TraceEnd.notStuck_ok _ _ _)
    rcases hc with ⟨v, k, t', s'', he, rfl⟩ | ⟨_, _, he, _⟩ | ⟨t₀, s₀, hp, rfl⟩
    · simp only [Except.ok.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      obtain ⟨e₂, hf, hc₂⟩ := ret v k _ _ hg hn.of_after
      exact ⟨_, (TraceM.run_except_bind _ _ _ _).2 (.inl ⟨_, _, _, _, hx, hf, rfl⟩), hc₂.after t⟩
    · cases he
    · exact short e₁ hx hp
  · exact (hn _ _ _ rfl).elim
  · obtain ⟨e₀, hx, hc⟩ := h _ _ hy (TraceEnd.notStuck_error _ _)
    rcases hc with ⟨_, _, _, _, he, _⟩ | ⟨r', t', he, rfl⟩ | ⟨t₀, s₀, hp, rfl⟩
    · cases he
    · exact ⟨_, (TraceM.run_except_bind _ _ _ _).2 (.inr (.inr ⟨r, t, hx, rfl⟩)),
        .inr (.inl ⟨r, t, rfl, rfl⟩)⟩
    · exact ⟨.ok (.ok .fuelExhausted, t₀, s₀), (TraceM.run_except_bind _ _ _ _).2
        (.inl ⟨_, _, _, .ok (.ok .fuelExhausted, [], s₀), hx,
          by rw [exh]; exact (TraceM.run_except_pure _ _ _).2 rfl, by simp [TraceEnd.after]⟩),
        .inr (.inr ⟨t₀, s₀, hp, rfl⟩)⟩

variable {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem]

theorem frame {j : Nat} {x y : Budget B (TraceState Mem unit) (Result (V × Nat))} (h : Cut j x y) :
    Cut j (inFrame x) (inFrame y) := by
  intro s e path hn
  obtain ⟨er, hr, rfl⟩ := (TraceM.run_inFrame _ _ _).1 path
  obtain ⟨e', hx, hc⟩ := h _ _ hr (notStuck_of_map (fun s => { s with mem := s.mem.exit }) hn)
  exact ⟨_, (TraceM.run_inFrame _ _ _).2 ⟨_, hx, rfl⟩, hc.map (fun s => { s with mem := s.mem.exit })⟩

theorem tail {j : Nat} {x y : Budget B (TraceState Mem unit) (Result (V × Nat))} (h : Cut j x y) :
    Cut j (inTail x) (inTail y) := by
  intro s e path hn
  obtain ⟨e', hx, hc⟩ := h _ _ ((TraceM.run_inTail _ _ _).1 path) hn
  exact ⟨_, (TraceM.run_inTail _ _ _).2 hx, hc⟩

theorem callWith {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d]
    [DialectDenote d (TraceM B (TraceState Mem unit))] {j : Nat}
    {run run' : Func d → Env d → List (Operation d) →
      Budget B (TraceState Mem unit) (Result (List (DVal d) × Nat))}
    (h : ∀ g env os, Cut j (run g env os) (run' g env os)) {g : Func d} {args : List (DVal d)} :
    Cut j (Func.callWith run g args) (Func.callWith run' g args) := by
  cases hen : g.enter args with
  | ok p =>
    obtain ⟨body, genv⟩ := p
    rw [Func.callWith_ok hen, Func.callWith_ok hen, Func.callBody, Func.callBody]
    exact bind fun _ => frame (bind fun _ =>
      bindResult (h _ _ _) (fun _ k => bind fun _ => ret j k _) rfl)
  | error st =>
    rw [Func.callWith_error hen, Func.callWith_error hen]
    exact stuck j st st

theorem tailBody {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d]
    [DialectDenote d (TraceM B (TraceState Mem unit))] {j : Nat}
    {run run' : Func d → Env d → List (Operation d) →
      Budget B (TraceState Mem unit) (Result (List (DVal d) × Nat))}
    {g : Func d} {args : List (DVal d)} {body : List (Operation d)}
    (h : ∀ g env os, Cut j (run g env os) (run' g env os)) :
    Cut j (Func.tailBody run g args body) (Func.tailBody run' g args body) := by
  rw [Func.tailBody, Func.tailBody]
  exact tail (bind fun _ => h _ _ _)

end Cut

variable {d : Dialect} [TyDenote d.Ty]

/-- Every path of an exchange with the world cuts to a smaller budget, when
the functions it calls back do. -/
theorem exchange_cut (j : Nat) (respond : CallBoundary d → TraceM B σ (CallResponse d))
    (enter : Nat → Func d → List (DVal d) → BodyResult d (TraceM B σ)) (limit : Nat)
    (ent : ∀ k, k ≤ limit → ∀ f vs, Cut j (enter k f vs) (enter (k + j) f vs)) :
    ∀ n, n ≤ limit → ∀ phase, Cut j
      (exchange respond n (fun k _ => enter k) n (Nat.le_refl _) phase)
      (exchange respond (n + j) (fun k _ => enter k) (n + j) (Nat.le_refl _) phase) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn phase
    rw [exchange.eq_def, exchange.eq_def (bound := n + j)]
    apply Cut.bind
    intro request
    cases request with
    | finish vs => exact Cut.ret _ _ _
    | invoke target args =>
      apply Cut.bindResult (ent _ hn _ _)
      · intro vals k
        cases n with
        | zero => exact Cut.exhausted _ _
        | succ prev =>
          dsimp only
          split
          · omega
          · rename_i n eq
            have heq : n = prev + j := by omega
            subst n
            rw [exchange_bound, exchange_bound (bound := prev + 1 + j), Nat.add_min_add_right]
            exact ih (min k prev) (by omega) (by omega) _
      · rfl

end Koan.CallInteraction

namespace Koan.CallInteraction

open Memory

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  {Mem B : Type} {unit : Mem → Nat} [DecidableEq Mem]
  [DialectDenote d (TraceM B (TraceState Mem unit))]

omit [DialectCall d] in
/-- An interactive call's paths cut to a smaller budget when the world's
rule's do: a marked declaration's frame runs the same slots, copies and
results around it, at either budget. -/
theorem interactCall_cut {j : Nat}
    {apply : Module d → Name → List d.Ty → List (DVal d) → List d.Ty → (fuel : Nat) →
      ((k : Nat) → k ≤ fuel → Func d → List (DVal d) → BodyResult d (TraceM B (TraceState Mem unit))) →
      BodyResult d (TraceM B (TraceState Mem unit))}
    {M : Module d} {name : Name} {ts : List d.Ty} {args : List (DVal d)} {rs : List d.Ty}
    {site : List (List Attr)}
    {n n' : Nat}
    {enter : (k : Nat) → k ≤ n → Func d → List (DVal d) → BodyResult d (TraceM B (TraceState Mem unit))}
    {enter' : (k : Nat) → k ≤ n' → Func d → List (DVal d) →
      BodyResult d (TraceM B (TraceState Mem unit))}
    (h : ∀ name args rs, Cut j (apply M name ts args rs n enter) (apply M name ts args rs n' enter')) :
    Cut j (CallInteraction.interactCall apply M name ts args rs site n enter)
      (CallInteraction.interactCall apply M name ts args rs site n' enter') := by
  unfold CallInteraction.interactCall
  split
  · next e _ =>
    unfold Func.extCallAwait
    split
    · refine Cut.bind fun slots => Cut.frame (Cut.bind fun args' => Cut.bindResult (h _ _ _) ?_ rfl)
      intro vs k
      dsimp only
      split
      · exact Cut.bind fun _ => Cut.ret _ _ _
      · exact Cut.stuck _ _ _
    · exact h _ _ _
  · exact h _ _ _

/-- Every path of a program with callbacks cuts to a smaller budget. -/
theorem runOps_cut (j : Nat)
    (respond : Respond d (TraceM B (TraceState Mem unit))) (mod : Module d)
    (fuel : Nat) :
    ∀ f env os, Cut j (Func.runOps (protocol := .ofResponses respond) mod fuel f env os)
      (Func.runOps (protocol := .ofResponses respond) mod (fuel + j) f env os) := by
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro f env os
    match fuel, os with
    | 0, _ => rw [Func.runOps]; exact Cut.exhausted _ _
    | n + 1, [] =>
      rw [show n + 1 + j = (n + j) + 1 by omega]
      conv => arg 2; rw [Func.runOps]
      conv => arg 3; rw [Func.runOps]
      exact Cut.stuck _ _ _
    | n + 1, o :: os =>
      have descend (a b : Nat) (ha : a ≤ n) (hb : b = a + j) (g : Func d) (env : Env d)
          (ops : List (Operation d)) :
          Cut j (Func.runOps (protocol := .ofResponses respond) mod a g env ops)
            (Func.runOps (protocol := .ofResponses respond) mod b g env ops) := by
        subst b
        exact ih a (by omega) _ _ _
      have ext (m m' : Nat) (hm : m ≤ n) (equal : m' = m + j) (g : Name) (ts rs : List d.Ty)
          (phase : CallBoundary d) :
          let enter := fun k (target : Func d) vs =>
            Func.callWith (fun g env os => Func.runOps (protocol := .ofResponses respond) mod k g env os)
              target vs
          Cut j (exchange (respond mod g ts rs) m (fun k _ => enter k) m (Nat.le_refl _) phase)
            (exchange (respond mod g ts rs) m' (fun k _ => enter k) m' (Nat.le_refl _) phase) := by
        dsimp only
        rw [equal]
        apply exchange_cut j _ _ m (fun k hk target vs => ?_) m (by omega)
        exact Cut.callWith fun _ _ _ => ih k (by omega) _ _ _
      rw [show n + 1 + j = (n + j) + 1 by omega]
      conv => arg 2; rw [Func.runOps]
      conv => arg 3; rw [Func.runOps]
      simp only [ofResponses]
      all_goals repeat' first
        | apply Cut.exhausted
        | apply Cut.stuck
        | apply Cut.ret
        | (apply Cut.callWith; intro _ _ _)
        | (apply Cut.tailBody; intro _ _ _)
        | apply Cut.bind; intro _
        | apply Cut.bindResult; rotate_left; intro _ _; rotate_left; rfl; rotate_left
        | (apply interactCall_cut; intro _ _ _; apply ext <;> omega)
        | apply ext <;> omega
        | apply descend <;> omega
        | exfalso; omega
        | exact ih _ (by omega) _ _ _
        | simp only [Nat.add_min_add_right]
        | split

/-- Every path of an entered function cuts to a smaller budget. -/
theorem enter_cut (j k : Nat)
    (respond : Respond d (TraceM B (TraceState Mem unit))) (mod : Module d)
    (g : Func d) (vs : List (DVal d)) :
    Cut j (enter respond mod k g vs) (enter respond mod (k + j) g vs) :=
  Cut.callWith fun g env os => runOps_cut j respond mod k g env os

end Koan.CallInteraction
