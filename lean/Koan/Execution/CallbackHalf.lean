import Koan.Execution.CallbackMoves
import Koan.Execution.CallbackPace
import Koan.Execution.TraceBranch

/-!
# Half steps of a callback run

A response of the world takes no fuel, so it is no `TStep` over budgets, whose
fuel is at least one. Every move is a `TStep` over _half steps_ (`CCfg.half`): a frame at `2 n` or `2 n + 1` half steps has the paths of the
budget `n`, and a waiting declaration has them one half step later, since its
request's other half is still to come. A move of `F` steps of fuel takes `2 F`
half steps between configurations of the same kind, one fewer into a waiting
declaration and one more out of it (`CCfg.halfFuel`), so a response takes one.
`CCfg.tStep_half` makes a `TStep` over half steps from what a move does at
each budget. `Koan.Execution.CallbackSteps` uses it for every move.
-/

namespace Koan.CallInteraction

open Memory

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  {A N : Type} [DecidableEq N] {w : N → Nat} [DialectDenote d (TraceM (Step A) (TraceState N w))]
  (respond : Respond d (TraceM (Step A) (TraceState N w))) (M : Module d)

/-- The half step that a configuration still has to take before its budget
counts: one for a waiting declaration, none for a frame. -/
def CCfg.pend : CCfg d N w → Nat
  | .run .. => 0
  | .wait .. | .framed .. => 1

/-- The marked traces of the paths of a configuration that run out of fuel at
each number of half steps. -/
def CCfg.half (c : CCfg d N w) (i : Nat) (mt : List (Step A)) : Prop :=
  if i < c.pend then mt = [] else c.exh respond M ((i - c.pend) / 2) mt

/-- The half steps of a move of `F` steps of fuel from `c` to `c₁`. -/
def CCfg.halfFuel (c c₁ : CCfg d N w) (F : Nat) : Nat := 2 * F + c.pend - c₁.pend

omit [DecidableEq d.Ty] [DialectCall d] [DecidableEq N] in
theorem CCfg.pend_le (c : CCfg d N w) : c.pend ≤ 1 := by cases c <;> simp [CCfg.pend]

/-- The steps over budgets that make a step over half steps: at each budget
`n`, the configuration has shown part of the move's trace, or all of it just
before a waiting declaration, or goes on by every path at a budget `m`. -/
theorem CCfg.tStep_half {c c₁ : CCfg d N w} {t : List (Step A)} {F : Nat}
    (ticks : Step.ticks t ≤ c.halfFuel c₁ F) (hF : c₁.pend < 2 * F + c.pend)
    (go : ∀ n, (2 * n + 1 + c₁.pend < 2 * F ∧ ∃ mt, c.exh respond M n mt ∧ mt <+: t) ∨
      (c.pend = 0 ∧ c₁.pend = 1 ∧ n + 1 = F ∧ c.exh respond M n t) ∨
      ∃ m, 2 * m + c₁.pend < 2 * n + c.pend ∧ n ≤ m + F ∧
        ∀ mt₁, c₁.exh respond M m mt₁ → c.exh respond M n (t ++ mt₁)) :
    TStep (c.half respond M) (c₁.half respond M) t (c.halfFuel c₁ F) := by
  refine ⟨ticks, fun i => ?_⟩
  have hp := c.pend_le
  have hp₁ := c₁.pend_le
  by_cases hi : i < c.pend
  · refine .inl ⟨by unfold CCfg.halfFuel; omega, [], ?_, List.nil_prefix⟩
    simp [CCfg.half, hi]
  have own : ∀ mt, c.exh respond M ((i - c.pend) / 2) mt → c.half respond M i mt := fun mt h => by
    simpa [CCfg.half, hi] using h
  rcases go ((i - c.pend) / 2) with ⟨hn, mt, hmt, hpre⟩ | ⟨h0, h1, hn, hall⟩ | ⟨m, hm, hle, hgo⟩
  · exact .inl ⟨by unfold CCfg.halfFuel; omega, mt, own _ hmt, hpre⟩
  · by_cases hr : i < c.halfFuel c₁ F
    · exact .inl ⟨hr, t, own _ hall, List.prefix_refl _⟩
    · unfold CCfg.halfFuel at hr ⊢
      refine .inr ⟨0, by omega, by omega, fun mt₁ h₁ => ?_⟩
      have : mt₁ = [] := by simpa [CCfg.half, h1] using h₁
      subst this
      rw [List.append_nil]
      exact own _ hall
  · refine .inr ⟨2 * m + (i - c.pend) % 2 + c₁.pend, by omega, by unfold CCfg.halfFuel; omega,
      fun mt₁ h₁ => own _ (hgo _ ?_)⟩
    unfold CCfg.half at h₁
    rwa [ite_eq_right (by omega), show (2 * m + (i - c.pend) % 2 + c₁.pend - c₁.pend) / 2 = m by omega] at h₁

/-- A frame with no fuel runs out of it after no marked trace. -/
theorem CCfg.exh_zero (f : Func d) (env : Env d) (os : List (Operation d)) (s : TraceState N w) :
    (CCfg.run f env os s).exh respond M 0 ([] : List (Step A)) := by
  refine ⟨s, ?_⟩
  simp only [CCfg.body, CCfg.state, program]
  rw [Func.runOps]
  exact (TraceM.run_except_pure _ _ _).2 rfl

/-- A first part that runs out of fuel makes the resumed caller do so. -/
theorem resume_exh {x : BodyResult d (TraceM (Step A) (TraceState N w))} {n : Nat} {f : Func d}
    {env : Env d} {o : Operation d} {os : List (Operation d)} {name : Name} {s s₁ : TraceState N w}
    {mt : List (Step A)} (h : x.run s (.ok (.ok .fuelExhausted, mt, s₁))) :
    (x >>= resume respond M n f env o os name).run s (.ok (.ok .fuelExhausted, mt, s₁)) :=
  (TraceM.run_except_bind _ _ _ _).2 (.inl ⟨.fuelExhausted, mt, s₁, .ok (.ok .fuelExhausted, [], s₁), h,
    (TraceM.run_except_pure _ _ _).2 rfl, by simp [TraceEnd.after]⟩)

/-- An entered body that runs out of fuel, after one of its entries, makes
the entry do so. -/
theorem enter_exh {n : Nat} {g : Func d} {vs : List (DVal d)} {body : List (Operation d)}
    {genv : Env d} {s s₁ : TraceState N w} {t mt : List (Step A)} {env : Env d}
    (hen : g.enter vs = .ok (body, genv)) (hE : Func.TEnters (Step A) g vs s t s₁ env)
    (h : (CCfg.run g env body s₁).exh respond M n mt) :
    ∃ s', (enter respond M n g vs).run s (.ok (.ok .fuelExhausted, t ++ mt, s')) := by
  obtain ⟨s₂, h⟩ := h
  exact ⟨_, (enter_exh_iff respond).2 ⟨_, _, _, _, _, _, _, hen, hE, h, rfl, rfl⟩⟩

/-- A function entered with no fuel does not return. -/
theorem enter_zero {g : Func d} {vs ret : List (DVal d)} {k : Nat} {t : List (Step A)}
    {s s₁ : TraceState N w} : ¬ (enter respond M 0 g vs).run s (.ok (.ok (.ret (ret, k)), t, s₁)) := by
  intro h
  obtain ⟨ops, genv, -, hp⟩ := (enter_iff respond (TraceEnd.notStuck_ok _ _ _)).1 h
  generalize hE : (Except.ok (Except.ok (Result.ret (ret, k)), t, s₁) :
    CompletedEnd d (Step A) (TraceState N w)) = E at hp
  cases hp with
  | slotUB => cases hE
  | enterUB => cases hE
  | leaveUB => cases hE
  | ret _ _ hr =>
    rw [program, Func.runOps] at hr
    cases (TraceM.run_except_pure _ _ _).1 hr
  | body _ _ hr =>
    rw [program, Func.runOps] at hr
    cases (TraceM.run_except_pure _ _ _).1 hr
    cases hE

/-- A waiting declaration runs out of fuel alike whatever fuel its caller
resumes with, at least the exchange's. -/
theorem wait_exh_resume (b m : Nat) (hb : b ≤ m) (f : Func d) (env : Env d) (o : Operation d)
    (os : List (Operation d)) (name : Name) (ts : List d.Ty) (phase : CallBoundary d)
    {s s₁ : TraceState N w} {mt : List (Step A)} :
    (exchange (respond M name ts (returnTypes o.op)) b (fun k _ => enter respond M k) b
      (Nat.le_refl _) phase >>= resume respond M m f env o os name).run s (.ok (.ok .fuelExhausted, mt, s₁)) ↔
    (exchange (respond M name ts (returnTypes o.op)) b (fun k _ => enter respond M k) b
      (Nat.le_refl _) phase >>= resume respond M b f env o os name).run s
        (.ok (.ok .fuelExhausted, mt, s₁)) := by
  have same : ∀ a t s', (exchange (respond M name ts (returnTypes o.op)) b (fun k _ => enter respond M k) b
      (Nat.le_refl _) phase).run s (.ok (.ok a, t, s')) →
      resume respond M m f env o os name a = resume respond M b f env o os name a := fun a t s' hx => by
    cases a with
    | fuelExhausted => rfl
    | ret p =>
      have hk := exchange_left_le _ _ b phase s p.1 p.2 t s' hx
      rw [resume_le respond M hk, resume_le respond M (Nat.le_trans hk hb)]
  rw [TraceM.run_except_bind, TraceM.run_except_bind]
  constructor
  · rintro (⟨a, t, s', e', hx, hf, he⟩ | h)
    · exact .inl ⟨a, t, s', e', hx, same a t s' hx ▸ hf, he⟩
    · exact .inr h
  · rintro (⟨a, t, s', e', hx, hf, he⟩ | h)
    · exact .inl ⟨a, t, s', e', hx, (same a t s' hx).symm ▸ hf, he⟩
    · exact .inr h

variable {respond M}

/-- With no step left for the call, the rule that picks the callee runs out
of fuel after its acts. -/
theorem CCfg.pick_exh {f : Func d} {env : Env d} {o : Operation d} {os : List (Operation d)}
    {s s₁ : TraceState N w} {args : HVector toType (sig o.op)} {δ : Nat} {sym : Name} {ts : List d.Ty}
    {cargs : HVector toType ts} {t₀ : List (Step A)} (hreg : o.ownsCoreRegion = false)
    (hargs : env.operands (sig o.op) o.operands = .ok args) (hT : isTerminator o.op = false)
    (hc : Func.TCallsAt M o args s δ sym ts cargs 0 t₀ s₁) :
    (CCfg.run f env (o :: os) s).exh respond M δ t₀ := by
  cases hc with
  | fixed _ => exact CCfg.exh_zero respond M _ _ _ _
  | picked hp hs =>
    exact ⟨_, (head_iff respond (TraceEnd.notStuck_ok _ _ _)).2
      (.call hreg hargs hT hp (.exhausted hp rfl hs))⟩

end Koan.CallInteraction
