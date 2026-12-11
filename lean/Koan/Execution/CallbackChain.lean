import Koan.Execution.CallbackFollow
import Koan.Execution.CallbackBranch

/-!
# Chains of moves of a callback run

The source follows a target's exchange with the world that the target
finishes as one block: a request, the world's responses and the callbacks
that return, and the finish, which `Keeps` selects as a whole
(`Koan.Execution.CallbackFollowAllows`). So a source step is a chain of
moves, not one move (`CCfg.Moves`).

A chain is a step over half steps (`CCfg.Moves.tStep`): a step followed by
a step is one (`TStep.append`). UB after a chain is UB before it
(`CCfg.Moves.ub`). A configuration whose run shows a stream at every
budget shows it over half steps, with deadlines twice as long and one more
(`CCfg.tShows_half`). So a source that allows a stream after a chain allows
it before, with the chain's acts first (`CCfg.Allows.lift`).
-/

namespace Koan

variable {A : Type}

/-- A move followed by a move is one move, after both traces and with both
fuels. -/
theorem TStep.append {R R₁ R₂ : Nat → List (Step A) → Prop} {t t₁ : List (Step A)} {F F₁ : Nat}
    (h : TStep R R₁ t F) (h₁ : TStep R₁ R₂ t₁ F₁) : TStep R R₂ (t ++ t₁) (F + F₁) where
  ticks_le := by
    rw [Step.ticks_append]
    have := h.ticks_le
    have := h₁.ticks_le
    omega
  go n := by
    rcases h.go n with ⟨hn, mt, hmt, hp⟩ | ⟨n₁, hlt, hle, hR⟩
    · exact .inl ⟨by omega, mt, hmt, hp.trans (List.prefix_append _ _)⟩
    · rcases h₁.go n₁ with ⟨hn₁, mt, hmt, hp⟩ | ⟨n₂, hlt₂, hle₂, hR₂⟩
      · exact .inl ⟨by omega, t ++ mt, hR _ hmt, (List.prefix_append_right_inj _).2 hp⟩
      · refine .inr ⟨n₂, by omega, by omega, fun mt₂ h₂ => ?_⟩
        rw [List.append_assoc]
        exact hR _ (hR₂ _ h₂)

end Koan

namespace Koan.CallInteraction

open Memory

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  {A N : Type} [DecidableEq N] {w : N → Nat} [DialectDenote d (TraceM (Step A) (TraceState N w))]
  (respond : Respond d (TraceM (Step A) (TraceState N w))) (M : Module d)

/-- Moves, one after another, after the marked trace `t` and with `H` half
steps of fuel. A chain has at least one move. -/
inductive CCfg.Moves : CCfg d N w → CCfg d N w → List (Step A) → Nat → Prop
  | single {c c₁ : CCfg d N w} {t : List (Step A)} {F : Nat} :
      CCfg.Move respond M c c₁ t F → CCfg.Moves c c₁ t (c.halfFuel c₁ F)
  | cons {c c₁ c₂ : CCfg d N w} {t t₁ : List (Step A)} {F H : Nat} :
      CCfg.Move respond M c c₁ t F → CCfg.Moves c₁ c₂ t₁ H →
      CCfg.Moves c c₂ (t ++ t₁) (c.halfFuel c₁ F + H)

variable {respond M}

/-- A chain of moves is a step over half steps. -/
theorem CCfg.Moves.tStep [HooksDefault d (TraceM (Step A) (TraceState N w))] (hone : OneStep respond)
    (hU : M.Unmarked) {c c₁ : CCfg d N w} {t : List (Step A)} {H : Nat}
    (h : CCfg.Moves respond M c c₁ t H) : TStep (c.half respond M) (c₁.half respond M) t H := by
  induction h with
  | single hmv => exact hmv.tStep hone hU
  | cons hmv _ ih => exact (hmv.tStep hone hU).append ih

/-- UB of the configuration that a chain goes on to is UB of the
configuration, after the chain's marked trace. -/
theorem CCfg.Moves.ub [HooksDefault d (TraceM (Step A) (TraceState N w))] (hU : M.Unmarked)
    {c c₁ : CCfg d N w} {t : List (Step A)} {H : Nat} (h : CCfg.Moves respond M c c₁ t H)
    {n : Nat} {r : String} {mt₁ : List (Step A)} (h₁ : c₁.ub respond M n r mt₁) :
    ∃ n', c.ub respond M n' r (t ++ mt₁) := by
  induction h generalizing n mt₁ with
  | single hmv => exact hmv.ub respond M hU h₁
  | cons hmv _ ih =>
    obtain ⟨n₁, h₂⟩ := ih h₁
    obtain ⟨n', h₃⟩ := hmv.ub respond M hU h₂
    exact ⟨n', by rwa [List.append_assoc]⟩

/-- A configuration whose run shows a stream at every budget shows it over
half steps, with each deadline twice as long and one more. -/
theorem CCfg.tShows_half {c : CCfg d N w} {S : Nat → Option A} {K : Nat → Nat}
    (h : TShows (c.exh respond M) S K) : TShows (c.half respond M) S (fun k => 2 * K k + 1) := by
  intro i
  have hp := c.pend_le
  by_cases hi : i < c.pend
  · refine ⟨[], by simp only [CCfg.half, hi, ↓reduceIte], fun _ _ h => by simp [Step.actsOf] at h,
      fun k _ hk => ?_⟩
    dsimp only at hk
    omega
  · obtain ⟨mt, hmt, hc, hk⟩ := h ((i - c.pend) / 2)
    refine ⟨mt, by simp only [CCfg.half, hi, ↓reduceIte]; exact hmt, hc, fun k ha hle => ?_⟩
    dsimp only at hle ⊢
    have h₁ := hk k ha (by omega)
    exact Nat.le_trans h₁ (Step.actsOf_prefix (Step.upTo_mono (by omega) mt)).length_le

variable [HRefinement A A]

/-- A source that allows a stream after a chain of moves allows it before,
with the chain's acts first, when the target's refine them. -/
theorem CCfg.Allows.lift [HooksDefault d (TraceM (Step A) (TraceState N w))] (hone : OneStep respond)
    (hU : M.Unmarked) {c c₁ : CCfg d N w} {t t' : List (Step A)} {H : Nat}
    (h : CCfg.Moves respond M c c₁ t H) (ht : Step.actsOf t ⊑ Step.actsOf t')
    {T : Nat → Option A} (h₁ : c₁.Allows respond M T) :
    c.Allows respond M (Stream.cat (Step.actsOf t') T) := by
  rcases h₁ with ⟨n, r, mt₁, hu, hs⟩ | ⟨S, K, hS, hr⟩
  · obtain ⟨n', hu'⟩ := h.ub hU hu
    refine .inl ⟨n', r, t ++ mt₁, hu', ?_⟩
    rw [Step.actsOf_append]
    exact hs.cat ht
  · exact .inr ⟨_, _, CCfg.tShows_of_half (TShows.step (h.tStep hone hU) (CCfg.tShows_half hS)),
      hr.cat ht⟩

end Koan.CallInteraction
