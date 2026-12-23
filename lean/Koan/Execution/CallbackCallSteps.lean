import Koan.Execution.CallbackChain

/-!
# A configuration goes on by the runs of the function it calls

A configuration that calls a function, by an op or by a callback that the
world asks for (`CCfg.Calls`), goes on by the function's dispatch: its
paths that run out of fuel are those of the configuration after the call's
acts (`CCfg.Calls.tStep`), as a step over half steps to the dispatch's
paths (`halfRun`, `enterExh`). The dispatch's UB is the configuration's
(`CCfg.Calls.ub`). So when the dispatch hits UB, or shows a stream at every
budget, the configuration allows the stream after the call's acts
(`CCfg.Calls.allows`).

A dispatch enters its function in one of the call's entries (#53). A black
box speaks of the dispatch, whichever entry it takes, so it is the
dispatch, not one entered frame, that the source follows into a black box.
A dispatch shows every stream that its function's ops show after one of
its entries that shows nothing (`enterExh_of_entered`). One that shows a
stream at unboundedly many budgets shows it so from one entry, when what a
call does at the places of a signature shows nothing and has finitely many
outcomes (`enterExh_good`), as `TGood.entry` says of traced calls.
-/

namespace Koan.CallInteraction

open Memory

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  {A N : Type} [DecidableEq N] {w : N → Nat} [DialectDenote d (TraceM (Step A) (TraceState N w))]
  (respond : Respond d (TraceM (Step A) (TraceState N w))) (M : Module d)

/-- The traces of a run's paths that run out of fuel at each number of half
steps: those of its budget, two half steps to a step. -/
def halfRun (R : Nat → List (Step A) → Prop) (i : Nat) (mt : List (Step A)) : Prop := R (i / 2) mt

/-- The marked traces of the paths of a function's dispatch that run out of
fuel at each budget. -/
def enterExh (g : Func d) (vs : List (DVal d)) (s : TraceState N w) (n : Nat) (mt : List (Step A)) :
    Prop :=
  ∃ s', (enter respond M n g vs).run s (.ok (.ok .fuelExhausted, mt, s'))

/-- The steps over budgets that make a step over half steps to a run: at
each budget `n`, the configuration has shown part of the step's trace, or
goes on by every path of the run at a budget `m`. -/
theorem CCfg.tStep_halfRun {c : CCfg d N w} {R : Nat → List (Step A) → Prop} {t : List (Step A)}
    {F : Nat} (ticks : Step.ticks t ≤ 2 * F + c.pend)
    (go : ∀ n, (2 * n + 1 < 2 * F ∧ ∃ mt, c.exh respond M n mt ∧ mt <+: t) ∨
      ∃ m, 2 * m < 2 * n + c.pend ∧ n ≤ m + F ∧ ∀ mt₁, R m mt₁ → c.exh respond M n (t ++ mt₁)) :
    TStep (c.half respond M) (halfRun R) t (2 * F + c.pend) := by
  refine ⟨ticks, fun i => ?_⟩
  have hp := c.pend_le
  by_cases hi : i < c.pend
  · refine .inl ⟨by omega, [], ?_, List.nil_prefix⟩
    simp [CCfg.half, hi]
  have own : ∀ mt, c.exh respond M ((i - c.pend) / 2) mt → c.half respond M i mt := fun mt h => by
    simpa [CCfg.half, hi] using h
  rcases go ((i - c.pend) / 2) with ⟨hn, mt, hmt, hpre⟩ | ⟨m, hm, hle, hgo⟩
  · exact .inl ⟨by omega, mt, own _ hmt, hpre⟩
  · refine .inr ⟨2 * m + (i - c.pend) % 2, by omega, by omega, fun mt₁ h₁ => own _ (hgo _ ?_)⟩
    unfold halfRun at h₁
    rwa [show (2 * m + (i - c.pend) % 2) / 2 = m by omega] at h₁

omit [DecidableEq N] in
/-- A run that shows a stream at every budget shows it over half steps, with
each deadline twice as long and one more. -/
theorem tShows_halfRun {R : Nat → List (Step A) → Prop} {S : Nat → Option A} {K : Nat → Nat}
    (h : TShows R S K) : TShows (halfRun R) S (fun k => 2 * K k + 1) := fun i => by
  obtain ⟨mt, hmt, hc, hk⟩ := h (i / 2)
  refine ⟨mt, hmt, hc, fun k ha hle => ?_⟩
  dsimp only at hle ⊢
  have h₁ := hk k ha (by omega)
  exact Nat.le_trans h₁ (Step.actsOf_prefix (Step.upTo_mono (by omega) mt)).length_le

/-- A configuration that calls a function goes on, after the call's acts, by
every path of the function's dispatch that runs out of fuel, when every op
and response shows exactly its step. -/
theorem CCfg.Calls.tStep (hone : OneStep respond) {c : CCfg d N w} {δ : Nat} {t₀ : List (Step A)}
    {s₁ : TraceState N w} {g : Func d} {vs : List (DVal d)} (h : c.Calls respond M δ t₀ s₁ g vs) :
    TStep (c.half respond M) (halfRun (enterExh respond M g vs s₁)) t₀
      (2 * (δ + 1 - c.pend) + c.pend) := by
  cases h with
  | @call f env o os s s₁ args δ sym ts cargs t₀ g hreg hargs hT hc hg =>
    have ht := (hone.calls hc).2
    refine CCfg.tStep_halfRun respond M (by simp only [CCfg.pend]; omega) fun n => ?_
    rcases Nat.lt_trichotomy n δ with hn | rfl | hn
    · have := hc.le
      obtain rfl : n = 0 := by (try simp only [CCfg.pend] at *); omega
      exact .inl ⟨by (try simp only [CCfg.pend] at *); omega, [], CCfg.exh_zero respond M _ _ _ _, List.nil_prefix⟩
    · exact .inl ⟨by (try simp only [CCfg.pend] at *); omega, t₀, CCfg.pick_exh hreg hargs hT hc, List.prefix_refl _⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + (δ - 0) + 1 := ⟨n - δ - 1, by (try simp only [CCfg.pend] at *); omega⟩
      refine .inr ⟨m, by (try simp only [CCfg.pend] at *); omega, by (try simp only [CCfg.pend] at *); omega, fun mt₁ ⟨s₂, h₁⟩ => ⟨s₂, ?_⟩⟩
      refine selectedPath respond (out := .ok (.ok .fuelExhausted, mt₁, s₂)) hreg hargs hT (hc.at m) ?_
      rw [dispatch_func respond M hg]
      exact resume_exh respond M h₁
  | @callback f env o os name ts phase s s₁ g vs t₀ hresp =>
    have ht := hone.response hresp
    have hph : phase.ticks ≤ 1 := by cases phase <;> simp [CallBoundary.ticks]
    refine CCfg.tStep_halfRun respond M (by simp only [CCfg.pend]; omega)
      fun n => .inr ⟨n, by simp [CCfg.pend], by (try simp only [CCfg.pend] at *); omega, fun mt₁ ⟨s₂, h₁⟩ => ⟨s₂, ?_⟩⟩
    refine resume_exh respond M ?_
    rw [exchange.eq_def]
    refine (TraceM.run_lift_bind _ _ _ _).2
      (.inl ⟨.invoke g vs, t₀, s₁, .ok (.ok .fuelExhausted, mt₁, s₂), hresp, ?_, rfl⟩)
    exact (TraceM.run_except_bind _ _ _ _).2 (.inl ⟨.fuelExhausted, mt₁, s₂,
      .ok (.ok .fuelExhausted, [], s₂), h₁, (TraceM.run_except_pure _ _ _).2 rfl, by simp [TraceEnd.after]⟩)
  | @frameCallback f env o os name ts as slots phase s s₁ g vs t₀ hresp =>
    have ht := hone.response hresp
    have hph : phase.ticks ≤ 1 := by cases phase <;> simp [CallBoundary.ticks]
    refine CCfg.tStep_halfRun respond M (by simp only [CCfg.pend]; omega)
      fun n => .inr ⟨n, by simp [CCfg.pend], by (try simp only [CCfg.pend] at *); omega, fun mt₁ ⟨s₂, h₁⟩ => ?_⟩
    have hx : (exchange (respond M name ts (requestedResults (returnTypes o.op) slots)) n
        (fun k _ => CallInteraction.enter respond M k) n (Nat.le_refl _) phase).run s (.ok (.ok .fuelExhausted, t₀ ++ mt₁, s₂)) := by
      rw [exchange.eq_def]
      refine (TraceM.run_lift_bind _ _ _ _).2
        (.inl ⟨.invoke g vs, t₀, s₁, .ok (.ok .fuelExhausted, mt₁, s₂), hresp, ?_, rfl⟩)
      exact (TraceM.run_except_bind _ _ _ _).2 (.inl ⟨.fuelExhausted, mt₁, s₂,
        .ok (.ok .fuelExhausted, [], s₂), h₁, (TraceM.run_except_pure _ _ _).2 rfl, by simp [TraceEnd.after]⟩)
    exact ⟨_, CCfg.framed_of_exchange respond M (f := f) (env := env) (os := os) (as := as) hx
      (fun _ _ _ h => by cases h)⟩

/-- UB of the dispatch of a function that a configuration calls is UB of the
configuration, after the call's acts. -/
theorem CCfg.Calls.ub {c : CCfg d N w} {δ : Nat} {t₀ : List (Step A)} {s₁ : TraceState N w}
    {g : Func d} {vs : List (DVal d)} (h : c.Calls respond M δ t₀ s₁ g vs) {n : Nat} {r : String}
    {mt : List (Step A)} (he : (CallInteraction.enter respond M n g vs).run s₁ (.error (r, mt))) :
    ∃ n', c.ub respond M n' r (t₀ ++ mt) := by
  unfold CCfg.ub
  cases h with
  | @call f env o os s s₁ args δ sym ts cargs t₀ g hreg hargs hT hc hg =>
    refine ⟨n + (δ - 0) + 1, selectedPath respond (out := .error (r, mt)) hreg hargs hT (hc.at n) ?_⟩
    rw [dispatch_func respond M hg]
    exact (TraceM.run_except_bind _ _ _ _).2 (.inr (.inr ⟨r, mt, he, rfl⟩))
  | @callback f env o os name ts phase s s₁ g vs t₀ hresp =>
    refine ⟨n, ?_⟩
    simp only [CCfg.body, CCfg.state]
    refine (TraceM.run_except_bind _ _ _ _).2 (.inr (.inr ⟨r, t₀ ++ mt, ?_, rfl⟩))
    rw [exchange.eq_def]
    refine (TraceM.run_lift_bind _ _ _ _).2
      (.inl ⟨.invoke g vs, t₀, s₁, .error (r, mt), hresp, ?_, rfl⟩)
    exact (TraceM.run_except_bind _ _ _ _).2 (.inr (.inr ⟨r, mt, he, rfl⟩))
  | @frameCallback f env o os name ts as slots phase s s₁ g vs t₀ hresp =>
    refine ⟨n, ?_⟩
    have hx : (exchange (respond M name ts (requestedResults (returnTypes o.op) slots)) n
        (fun k _ => CallInteraction.enter respond M k) n (Nat.le_refl _) phase).run s (.error (r, t₀ ++ mt)) := by
      rw [exchange.eq_def]
      refine (TraceM.run_lift_bind _ _ _ _).2
        (.inl ⟨.invoke g vs, t₀, s₁, .error (r, mt), hresp, ?_, rfl⟩)
      exact (TraceM.run_except_bind _ _ _ _).2 (.inr (.inr ⟨r, mt, he, rfl⟩))
    exact (CCfg.framed_of_exchange respond M (f := f) (env := env) (os := os) (as := as) hx (fun _ _ _ h => by cases h))

variable {respond M} in
/-- A dispatch shows every stream that its function's ops show at every
budget after one of its entries that shows nothing. -/
theorem enterExh_of_entered {g : Func d} {vs : List (DVal d)} {body : List (Operation d)}
    {genv : Env d} {s s₁ : TraceState N w} {env : Env d} (hen : g.enter vs = .ok (body, genv))
    (hE : Func.TEnters (Step A) g vs s [] s₁ env) {T : Nat → Option A} {K : Nat → Nat}
    (h : TShows ((CCfg.run g env body s₁).exh respond M) T K) :
    TShows (enterExh respond M g vs s) T K :=
  h.mono fun _ _ hx => enter_exh respond M hen hE hx

variable [HRefinement A A]

/-- A configuration that calls a function allows a stream after acts that
refine the call's, when the function's dispatch hits UB after acts that the
stream first shows, refined, or shows at every budget a stream that it
refines, and every op and response shows exactly its step. -/
theorem CCfg.Calls.allows (hone : OneStep respond) {c : CCfg d N w} {δ : Nat} {t₀ t₀' : List (Step A)}
    {s₁ : TraceState N w} {g : Func d} {vs : List (DVal d)} (h : c.Calls respond M δ t₀ s₁ g vs)
    (ht : Step.actsOf t₀ ⊑ Step.actsOf t₀') {T : Nat → Option A}
    (hal : (∃ n r mt, (CallInteraction.enter respond M n g vs).run s₁ (.error (r, mt)) ∧
        Stream.ShowsRefined (Step.actsOf mt) T) ∨
      ∃ S K, TShows (enterExh respond M g vs s₁) S K ∧ Stream.IsRefinedBy S T) :
    c.Allows respond M (Stream.cat (Step.actsOf t₀') T) := by
  rcases hal with ⟨n, r, mt, he, hs⟩ | ⟨S, K, hS, hr⟩
  · obtain ⟨n', hu⟩ := h.ub respond M he
    refine .inl ⟨n', r, t₀ ++ mt, hu, ?_⟩
    rw [Step.actsOf_append]
    exact hs.cat ht
  · exact .inr ⟨_, _, CCfg.tShows_of_half (TShows.step (h.tStep respond M hone)
      (tShows_halfRun hS)), hr.cat ht⟩

end Koan.CallInteraction

namespace Koan.CallInteraction

open Memory

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  {E Ans N : Type} [DecidableEq N] {w : N → Nat}
  [DialectDenote d (TraceM (Step (Act E Ans)) (TraceState N w))]
  {respond : Respond d (TraceM (Step (Act E Ans)) (TraceState N w))} {M : Module d}

/-- A dispatch that shows a stream at unboundedly many budgets shows it so
from its function's ops after one of its entries, when what a call does at
the places of a signature shows nothing and has finitely many outcomes. -/
theorem enterExh_good (hsil : HooksSilent (Step (Act E Ans)) (TraceState N w) d)
    (hfin : HooksStepFinite d E Ans (TraceState N w)) {g : Func d} {vs : List (DVal d)}
    {s : TraceState N w} {body : List (Operation d)} {genv : Env d}
    (hen : g.enter vs = .ok (body, genv)) {T : Nat → Option (Act E Ans)} {K : Nat → Nat}
    (h : TGood (enterExh respond M g vs s) T K) :
    ∃ s₁ env, Func.TEnters (Step (Act E Ans)) g vs s [] s₁ env ∧
      TGood ((CCfg.run g env body s₁).exh respond M) T K := by
  obtain ⟨L, hL⟩ := Func.TEnters.finite hfin g vs s (fun _ => none)
  obtain ⟨⟨t, s₁, env⟩, -, hoft⟩ := List.exists_often_of_mem (L := L)
    (Q := fun m (x : List (Step (Act E Ans)) × TraceState N w × Env d) =>
      Func.TEnters (Step (Act E Ans)) g vs s x.1 x.2.1 x.2.2 ∧
        ∃ n, m ≤ n ∧ ∃ mt, (CCfg.run g x.2.2 body x.2.1).exh respond M n mt ∧
          TGood.Sees T K m mt) fun m => by
      obtain ⟨n, hn, mt, ⟨s', hmt⟩, hs⟩ := h m m
      obtain ⟨ops, genv', t, s₁, env, mt₁, s₂, hen', hE, hx, rfl, -⟩ :=
        (enter_exh_iff respond).1 hmt
      rw [hen] at hen'
      cases hen'
      obtain rfl := hE.silent hsil
      exact ⟨m, Nat.le_refl _, ([], s₁, env), hL _ _ _ hE (fun i a h => nomatch h),
        hE, n, hn, mt₁, ⟨s₂, hx⟩, hs⟩
  obtain ⟨_, -, hE, -⟩ := hoft 0
  obtain rfl := hE.silent hsil
  refine ⟨s₁, env, hE, fun k B => ?_⟩
  obtain ⟨m, hm, -, n, hmn, mt, hx, hs⟩ := hoft (max k B)
  exact ⟨n, Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) hm) hmn, mt, hx,
    hs.mono (Nat.le_trans (Nat.le_max_left _ _) hm)⟩

end Koan.CallInteraction
