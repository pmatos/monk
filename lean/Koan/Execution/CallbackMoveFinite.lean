import Koan.Execution.CallbackFinite
import Koan.Execution.CallbackFirst
import Koan.Execution.TraceCallsFinite
import Koan.Execution.TraceEntersFinite

/-!
# Finitely many moves of a callback run

Given the world's answers, a configuration of a run with callbacks calls
finitely many functions (`CCfg.calls_finite`) and has finitely many moves of
at most two steps of fuel (`CCfg.moves_finite`), when ops, rules that pick a
callee and responses of the world have finitely many outcomes (`Finite`).
`Listed` is the property that one list holds every value of a predicate. The
moves are a union of such predicates, one for each way to go on.
-/

namespace Koan

/-- A list holds every value that meets `P`. -/
def Listed {α : Type} (P : α → Prop) : Prop := ∃ L : List α, ∀ a, P a → a ∈ L

namespace Listed

variable {α β : Type} {P : α → Prop} {Q : β → Prop}

theorem mono {P' : α → Prop} (h : Listed P) (hP : ∀ a, P' a → P a) : Listed P' :=
  h.imp fun _ hL a ha => hL a (hP a ha)

theorem or {P' : α → Prop} (h : Listed P) (h' : Listed P') : Listed fun a => P a ∨ P' a := by
  obtain ⟨L, hL⟩ := h
  obtain ⟨L', hL'⟩ := h'
  exact ⟨L ++ L', fun a ha => List.mem_append.2 (ha.imp (hL a) (hL' a))⟩

/-- At most one value meets `P`. -/
theorem unique (h : ∀ a b, P a → P b → a = b) : Listed P := by
  by_cases hp : ∃ a, P a
  · obtain ⟨a, ha⟩ := hp
    exact ⟨[a], fun b hb => List.mem_singleton.2 (h b a hb ha)⟩
  · exact ⟨[], fun a ha => absurd ⟨a, ha⟩ hp⟩

/-- Listed values, each with a list of those it goes on to. -/
theorem bind {R : α → β → Prop} (h : Listed P) (hR : ∀ a, P a → Listed (R a)) :
    Listed fun b => ∃ a, P a ∧ R a b := by
  obtain ⟨L, hL⟩ := h
  obtain ⟨C, hC⟩ := List.exists_cover (L := L) (P := fun a b => P a ∧ R a b) fun a _ => by
    by_cases ha : P a
    · obtain ⟨C, hC⟩ := hR a ha
      exact ⟨C, fun b hb => hC b hb.2⟩
    · exact ⟨[], fun b hb => absurd hb.1 ha⟩
  exact ⟨C, fun b ⟨a, ha, hb⟩ => hC a (hL a ha) b ⟨ha, hb⟩⟩

theorem map (h : Listed P) (f : α → β) : Listed fun b => ∃ a, P a ∧ b = f a :=
  h.bind fun _ _ => unique fun _ _ h₁ h₂ => h₁.trans h₂.symm

end Listed

namespace CallInteraction

open Memory

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  {E Ans N : Type} [DecidableEq N] {w : N → Nat}
  [DialectDenote d (TraceM (Step (Act E Ans)) (TraceState N w))]
  {respond : Respond d (TraceM (Step (Act E Ans)) (TraceState N w))} {M : Module d}

/-- An entered function has finitely many outcomes at one budget, given the
world's answers. -/
theorem enter_finite (hfin : Finite respond) (hU : M.Unmarked) (n : Nat) (g : Func d) (vs : List (DVal d)) :
    ExceptStepFinite (enter respond M n g vs) :=
  ExceptStepFinite.callWith hfin.hooks fun g env body => runOps_finite respond hfin M hU n g env body

omit [DecidableEq N] in
/-- An op calls finitely many symbols on finitely many arguments, after
finitely many acts that agree with an answer stream, from finitely many
traced states. -/
theorem listed_calls (hfin : Finite respond) (o : Operation d) (args : HVector toType (sig o.op))
    (s : TraceState N w) (ans : Nat → Option Ans) :
    Listed fun κ : Nat × List (Step (Act E Ans)) × TraceState N w × Name × List d.Ty × List (DVal d) =>
      ∃ ts, ∃ cargs : HVector toType ts, Func.TCallsAt M o args s κ.1 κ.2.2.2.1 ts cargs 0 κ.2.1 κ.2.2.1 ∧
        κ.2.2.2.2 = (ts, cargs.toDVals) ∧ Act.Agrees ans (Step.actsOf κ.2.1) := by
  by_cases hp : callee? o.op = some .picked
  · obtain ⟨L, hL⟩ := hfin.pick o.op (M.callable (sig o.op).tail (returnTypes o.op)) args hp s ans
    refine ⟨L.map fun p => (1, p.2.1, p.2.2, p.1, (sig o.op).tail, args.tail.toDVals), ?_⟩
    rintro ⟨δ, t₀, s₁, sym, _⟩ ⟨ts, cargs, hc, rfl, hag⟩
    cases hc with
    | fixed hf => rw [hp] at hf; cases hf
    | picked _ hs => exact List.mem_map.2 ⟨_, hL _ _ _ hs hag, rfl⟩
  · refine Listed.unique ?_
    rintro ⟨δ, t₀, s₁, sym, _⟩ ⟨δ', t₀', s₁', sym', _⟩ ⟨ts, cargs, hc, rfl, -⟩ ⟨ts', cargs', hc', rfl, -⟩
    cases hc with
    | picked hf => exact absurd hf hp
    | fixed hf =>
      cases hc' with
      | picked hf' => exact absurd hf' hp
      | fixed hf' =>
        rw [hf] at hf'
        cases hf'
        rfl

omit [DecidableEq N] in
/-- And so does a tail call. -/
theorem listed_tails (hfin : Finite respond) (f : Func d) (o : Operation d)
    (args : HVector toType (sig o.op)) (s : TraceState N w) (ans : Nat → Option Ans) :
    Listed fun κ : List (Step (Act E Ans)) × TraceState N w × Name × List (DVal d) =>
      ∃ δ ts, ∃ cargs : HVector toType ts, Func.TTailsAt M f o args s δ κ.2.2.1 ts cargs 0 κ.1 κ.2.1 ∧
        κ.2.2.2 = cargs.toDVals ∧ Act.Agrees ans (Step.actsOf κ.1) := by
  by_cases hp : callee? o.op = some .picked
  · obtain ⟨L, hL⟩ := hfin.pick o.op (M.tailCallable (sig o.op).tail f.results f.resultAttrsAll) args hp s ans
    refine ⟨L.map fun p => (p.2.1, p.2.2, p.1, args.tail.toDVals), ?_⟩
    rintro ⟨t₀, s₁, sym, vs⟩ ⟨δ, ts, cargs, hc, rfl, hag⟩
    cases hc with
    | fixed hf => rw [hp] at hf; cases hf
    | picked _ hs => exact List.mem_map.2 ⟨_, hL _ _ _ hs hag, rfl⟩
  · refine Listed.unique ?_
    rintro ⟨t₀, s₁, sym, vs⟩ ⟨t₀', s₁', sym', vs'⟩ ⟨δ, ts, cargs, hc, rfl, -⟩ ⟨δ', ts', cargs', hc', rfl, -⟩
    cases hc with
    | picked hf => exact absurd hf hp
    | fixed hf =>
      cases hc' with
      | picked hf' => exact absurd hf' hp
      | fixed hf' =>
        rw [hf] at hf'
        cases hf'
        rfl

omit [DecidableEq N] in
/-- A configuration calls finitely many functions, after finitely many acts
that agree with an answer stream, from finitely many traced states. -/
theorem CCfg.calls_finite (hfin : Finite respond) (c : CCfg d N w) (ans : Nat → Option Ans) :
    Listed fun κ : Nat × List (Step (Act E Ans)) × TraceState N w × Func d × List (DVal d) =>
      c.Calls respond M κ.1 κ.2.1 κ.2.2.1 κ.2.2.2.1 κ.2.2.2.2 ∧ Act.Agrees ans (Step.actsOf κ.2.1) := by
  cases c with
  | wait f env o os name ts phase s =>
    obtain ⟨L, hL⟩ := hfin.response M name ts (returnTypes o.op) phase s ans
    refine (Listed.map (P := fun p => p ∈ L) ⟨L, fun _ h => h⟩ fun p => (0, p.2.1, p.2.2, p.1)).bind
      (R := fun p κ => ∃ g vs, p.2.2.2 = CallResponse.invoke g vs ∧ κ = (p.1, p.2.1, p.2.2.1, g, vs))
      (fun p _ => Listed.unique ?_) |>.mono ?_
    · rintro _ _ ⟨g, vs, h, rfl⟩ ⟨g', vs', h', rfl⟩
      rw [h] at h'
      cases h'
      rfl
    · rintro ⟨δ, t₀, s₁, g, vs⟩ ⟨hc, hag⟩
      cases hc with
      | callback hr => exact ⟨_, ⟨_, hL _ _ _ hr hag, rfl⟩, g, vs, rfl, rfl⟩
  | run f env os s =>
    cases os with
    | nil => exact ⟨[], fun κ h => by cases h.1⟩
    | cons o os =>
      cases hargs : env.operands (sig o.op) o.operands with
      | error _ =>
        refine ⟨[], ?_⟩
        rintro ⟨δ, t₀, s₁, g, vs⟩ ⟨hc, -⟩
        cases hc with
        | call _ ha => rw [hargs] at ha; cases ha
      | ok args =>
        refine (listed_calls (M := M) hfin o args s ans).bind
          (R := fun p κ => ∃ g, M.func? p.2.2.2.1 = some g ∧ κ = (p.1, p.2.1, p.2.2.1, g, p.2.2.2.2.2))
          (fun p _ => Listed.unique ?_) |>.mono ?_
        · rintro _ _ ⟨g, h, rfl⟩ ⟨g', h', rfl⟩
          rw [h] at h'
          cases h'
          rfl
        · rintro ⟨δ, t₀, s₁, g, vs⟩ ⟨hc, hag⟩
          cases hc with
          | @call _ _ _ _ _ _ args' _ sym ts cargs _ _ _ ha _ hc hg =>
            rw [hargs] at ha
            cases ha
            exact ⟨(δ, t₀, s₁, sym, ts, cargs.toDVals), ⟨ts, cargs, hc, rfl, hag⟩, g, hg, rfl⟩

/-- A configuration has finitely many moves of at most two steps of fuel whose
acts agree with an answer stream. -/
theorem CCfg.moves_finite (hfin : Finite respond) (hU : M.Unmarked) (c : CCfg d N w) (ans : Nat → Option Ans) :
    Listed fun p : CCfg d N w × List (Step (Act E Ans)) =>
      ∃ F, CCfg.Move respond M c p.1 p.2 F ∧ F ≤ 2 ∧ Act.Agrees ans (Step.actsOf p.2) := by
  -- The moves that enter a function that the configuration calls, or go past its return.
  have called : Listed fun p : CCfg d N w × List (Step (Act E Ans)) => ∃ κ : Nat × List (Step (Act E Ans)) ×
      TraceState N w × Func d × List (DVal d),
      (c.Calls respond M κ.1 κ.2.1 κ.2.2.1 κ.2.2.2.1 κ.2.2.2.2 ∧ Act.Agrees ans (Step.actsOf κ.2.1)) ∧
      ((∃ q, κ.2.2.2.1.enter κ.2.2.2.2 = .ok q ∧ ∃ t₁ s₂ env₁,
        Func.TEnters (Step (Act E Ans)) κ.2.2.2.1 κ.2.2.2.2 κ.2.2.1 t₁ s₂ env₁ ∧
        Act.Agrees (fun i => ans ((Step.actsOf κ.2.1).length + i)) (Step.actsOf t₁) ∧
        p = (.run κ.2.2.2.1 env₁ q.1 s₂, κ.2.1 ++ t₁)) ∨
      ∃ U, U < 2 ∧ ∃ ret k t s₂, (enter respond M U κ.2.2.2.1 κ.2.2.2.2).run κ.2.2.1
        (.ok (.ok (.ret (ret, k)), t, s₂)) ∧
        Act.Agrees (fun i => ans ((Step.actsOf κ.2.1).length + i)) (Step.actsOf t) ∧
        p = (c.after ret s₂, κ.2.1 ++ t)) := by
    refine (CCfg.calls_finite (M := M) hfin c ans).bind fun κ _ => Listed.or ?_ ?_
    · obtain ⟨L, hL⟩ := Func.TEnters.finite hfin.hooks κ.2.2.2.1 κ.2.2.2.2 κ.2.2.1
        fun i => ans ((Step.actsOf κ.2.1).length + i)
      refine ((Listed.unique (P := fun q => κ.2.2.2.1.enter κ.2.2.2.2 = .ok q) ?_).bind
        (R := fun q p => ∃ r ∈ L, p = (CCfg.run κ.2.2.2.1 r.2.2 q.1 r.2.1, κ.2.1 ++ r.1))
        fun q _ => ⟨L.map fun r => (CCfg.run κ.2.2.2.1 r.2.2 q.1 r.2.1, κ.2.1 ++ r.1), ?_⟩).mono ?_
      · rintro _ _ h h'
        rw [h] at h'
        cases h'
        rfl
      · rintro p ⟨r, hr, rfl⟩
        exact List.mem_map.2 ⟨r, hr, rfl⟩
      · rintro p ⟨q, hq, t₁, s₂, env₁, hE, hag, rfl⟩
        exact ⟨q, hq, _, hL _ _ _ hE hag, rfl⟩
    · refine (Listed.bind (P := fun U => U < 2) ⟨[0, 1], fun U h => ?_⟩ fun U _ => ?_)
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega
      · obtain ⟨L, hL⟩ := enter_finite hfin hU U κ.2.2.2.1 κ.2.2.2.2 κ.2.2.1
          fun i => ans ((Step.actsOf κ.2.1).length + i)
        refine (Listed.bind (P := fun r => r ∈ L) ⟨L, fun _ h => h⟩
          (R := fun r p => ∃ ret k, r.1 = .ret (ret, k) ∧ p = (c.after ret r.2.2, κ.2.1 ++ r.2.1))
          fun r _ => Listed.unique ?_).mono ?_
        · rintro _ _ ⟨ret, k, h, rfl⟩ ⟨ret', k', h', rfl⟩
          rw [h] at h'
          cases h'
          rfl
        · rintro p ⟨ret, k, t, s₂, hx, hag, rfl⟩
          exact ⟨_, hL _ _ _ hx hag, ret, k, rfl, rfl⟩
  cases c with
  | wait f env o os name ts phase s =>
    obtain ⟨L, hL⟩ := hfin.response M name ts (returnTypes o.op) phase s ans
    refine (called.or (Listed.bind (P := fun r => r ∈ L) ⟨L, fun _ h => h⟩
      (R := fun r p => ∃ vs, r.1 = .finish vs ∧
        p = (CCfg.run f ((o.results.map (·.1)).zip vs ++ env) os r.2.2, r.2.1))
      fun r _ => Listed.unique ?_)).mono ?_
    · rintro _ _ ⟨vs, h, rfl⟩ ⟨vs', h', rfl⟩
      rw [h] at h'
      cases h'
      rfl
    · rintro ⟨c₁, t⟩ ⟨F, hm, hF, hag⟩
      cases hm with
      | finish hr => exact .inr ⟨_, hL _ _ _ hr hag, _, rfl, rfl⟩
      | callback hr hen hE =>
        obtain ⟨h₁, h₂⟩ := Act.agrees_actsOf_append hag
        exact .inl ⟨(0, _, _, _, _), ⟨.callback hr, h₁⟩, .inl ⟨_, hen, _, _, _, hE, h₂, rfl⟩⟩
      | @back _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ U _ hr hx =>
        obtain ⟨h₁, h₂⟩ := Act.agrees_actsOf_append hag
        exact .inl ⟨(0, _, _, _, _), ⟨.callback hr, h₁⟩, .inr ⟨U, by omega, _, _, _, _, hx, h₂, rfl⟩⟩
  | run f env os s =>
    cases os with
    | nil => exact ⟨[], fun _ ⟨_, h, _⟩ => by cases h⟩
    | cons o os =>
      cases hargs : env.operands (sig o.op) o.operands with
      | error _ =>
        refine ⟨[], fun p ⟨F, h, _⟩ => ?_⟩
        rcases p with ⟨c₁, t⟩
        cases h <;> simp_all
      | ok args =>
        have denotes : Listed fun p : CCfg d N w × List (Step (Act E Ans)) =>
            isTerminator o.op = false ∧ callee? o.op = none ∧ ∃ rs t s₁,
              DialectDenote.denote (m := TraceM (Step (Act E Ans)) (TraceState N w)) o.op args s
                (.ok (rs, t, s₁)) ∧ Act.Agrees ans (Step.actsOf t) ∧
              p = (.run f ((o.results.map (·.1)).zip rs.toDVals ++ env) os s₁, t) := by
          by_cases hk : isTerminator o.op = false ∧ callee? o.op = none
          · obtain ⟨L, hL⟩ := hfin.denote o.op args hk.1 hk.2 s ans
            refine (Listed.map (P := fun r => r ∈ L) ⟨L, fun _ h => h⟩ fun r =>
              (CCfg.run f ((o.results.map (·.1)).zip r.1.toDVals ++ env) os r.2.2, r.2.1)).mono ?_
            rintro p ⟨-, -, rs, t, s₁, hx, hag, rfl⟩
            exact ⟨_, hL _ _ _ hx hag, rfl⟩
          · exact ⟨[], fun p hp => absurd ⟨hp.1, hp.2.1⟩ hk⟩
        have exits : Listed fun p : CCfg d N w × List (Step (Act E Ans)) =>
            isTerminator o.op = true ∧ callee? o.op = none ∧ ∃ i t s₁ q,
              DialectDenote.exit (m := TraceM (Step (Act E Ans)) (TraceState N w)) o.op args s
                (.ok (.goto i, t, s₁)) ∧ f.jump env o.succs i = .ok q ∧ Act.Agrees ans (Step.actsOf t) ∧
              p = (.run f q.2 q.1.body s₁, t) := by
          by_cases hk : isTerminator o.op = true ∧ callee? o.op = none
          · obtain ⟨L, hL⟩ := hfin.exit o.op args hk.1 hk.2 s ans
            refine (Listed.bind (P := fun r => r ∈ L) ⟨L, fun _ h => h⟩
              (R := fun r p => ∃ i q, r.1 = .goto i ∧ f.jump env o.succs i = .ok q ∧
                p = (CCfg.run f q.2 q.1.body r.2.2, r.2.1)) fun r _ => Listed.unique ?_).mono ?_
            · rintro _ _ ⟨i, q, h, hq, rfl⟩ ⟨i', q', h', hq', rfl⟩
              rw [h] at h'
              cases h'
              rw [hq] at hq'
              cases hq'
              rfl
            · rintro p ⟨-, -, i, t, s₁, q, hx, hq, hag, rfl⟩
              exact ⟨_, hL _ _ _ hx hag, i, q, rfl, hq, rfl⟩
          · exact ⟨[], fun p hp => absurd ⟨hp.1, hp.2.1⟩ hk⟩
        have tails := (listed_tails (M := M) hfin f o args s ans).bind
          (R := fun κ (p : CCfg d N w × List (Step (Act E Ans))) => ∃ g q, M.func? κ.2.2.1 = some g ∧
            g.enter κ.2.2.2 = .ok q ∧ ∃ t₁ s₂ env₁,
              Func.TTailEnters (Step (Act E Ans)) g κ.2.2.2 κ.2.1 t₁ s₂ env₁ ∧
              Act.Agrees (fun i => ans ((Step.actsOf κ.1).length + i)) (Step.actsOf t₁) ∧
              p = (.run g env₁ q.1 s₂, κ.1 ++ t₁))
          fun κ _ => by
            cases hg : M.func? κ.2.2.1 with
            | none => exact ⟨[], fun _ ⟨_, _, h, _⟩ => by cases h⟩
            | some g =>
              obtain ⟨L, hL⟩ := Func.TTailEnters.finite hfin.hooks g κ.2.2.2 κ.2.1
                fun i => ans ((Step.actsOf κ.1).length + i)
              refine ((Listed.unique (P := fun q => g.enter κ.2.2.2 = .ok q) ?_).bind
                (R := fun q p => ∃ r ∈ L, p = (CCfg.run g r.2.2 q.1 r.2.1, κ.1 ++ r.1))
                fun q _ => ⟨L.map fun r => (CCfg.run g r.2.2 q.1 r.2.1, κ.1 ++ r.1), ?_⟩).mono ?_
              · rintro _ _ h h'
                rw [h] at h'
                cases h'
                rfl
              · rintro p ⟨r, hr, rfl⟩
                exact List.mem_map.2 ⟨r, hr, rfl⟩
              · rintro p ⟨g', q, hg', hq, t₁, s₂, env₁, hE, hag, rfl⟩
                cases Option.some.inj hg'
                exact ⟨q, hq, _, hL _ _ _ hE hag, rfl⟩
        have requests := (listed_calls (M := M) hfin o args s ans).map fun κ =>
          (CCfg.wait f env o os κ.2.2.2.1 κ.2.2.2.2.1 (.invoke κ.2.2.2.2.2) κ.2.2.1, κ.2.1)
        refine (called.or (denotes.or (exits.or (tails.or requests)))).mono ?_
        rintro ⟨c₁, t⟩ ⟨F, hm, hF, hag⟩
        cases hm with
        | denote _ ha hT hc hx _ =>
          rw [hargs] at ha
          cases ha
          exact .inr (.inl ⟨hT, hc, _, _, _, hx, hag, rfl⟩)
        | goto _ ha hT _ hx hj hc =>
          rw [hargs] at ha
          cases ha
          exact .inr (.inr (.inl ⟨hT, hc, _, _, _, _, hx, hj, hag, rfl⟩))
        | tail _ ha _ _ hc hg _ hen hE =>
          rw [hargs] at ha
          cases ha
          obtain ⟨h₁, h₂⟩ := Act.agrees_actsOf_append hag
          exact .inr (.inr (.inr (.inl ⟨(_, _, _, _), ⟨_, _, _, hc, rfl, h₁⟩, _, _, hg, hen, _, _, _, hE, h₂,
            rfl⟩)))
        | request _ ha _ hc _ _ =>
          rw [hargs] at ha
          cases ha
          exact .inr (.inr (.inr (.inr ⟨(_, _, _, _, _, _), ⟨_, _, hc, rfl, hag⟩, rfl⟩)))
        | enter hreg ha hT hc hg hen hE =>
          obtain ⟨h₁, h₂⟩ := Act.agrees_actsOf_append hag
          exact .inl ⟨(_, _, _, _, _), ⟨.call hreg ha hT hc hg, h₁⟩, .inl ⟨_, hen, _, _, _, hE, h₂, rfl⟩⟩
        | @ret _ _ _ _ _ _ _ _ _ _ _ _ _ _ U _ _ _ hreg ha hT hc hg hx =>
          obtain ⟨h₁, h₂⟩ := Act.agrees_actsOf_append hag
          exact .inl ⟨(_, _, _, _, _), ⟨.call hreg ha hT hc hg, h₁⟩,
            .inr ⟨U, by omega, _, _, _, _, hx, h₂, rfl⟩⟩

end CallInteraction

end Koan
