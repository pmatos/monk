import Koan.Execution.CallbackMoveSel
import Koan.Execution.CallbackSteps
import Koan.Execution.TraceGoodBranch

/-!
# The target's branch of moves, with callbacks

A configuration whose run shows a stream at unboundedly many budgets starts a
branch of moves (`CCfg.good_branch`). The moves show all of the stream, since a
branch that shows no more steps enters callees forever and its paths show
nothing (`CCfg.silent_moves`). So each configuration of the branch shows, at
every budget, the stream after the moves before it (`CCfg.tShows_branch`). The
deadlines count half steps, and hold over budgets too (`CCfg.tShows_of_half`).
-/

namespace Koan.CallInteraction

open Memory

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  {N : Type} [DecidableEq N] {w : N → Nat}

section

variable {A : Type} [DialectDenote d (TraceM (Step A) (TraceState N w))]
  {respond : Respond d (TraceM (Step A) (TraceState N w))} {M : Module d}

/-- A configuration that shows a stream over half steps shows it, with the
same deadlines, over budgets. -/
theorem CCfg.tShows_of_half {c : CCfg d N w} {S : Nat → Option A} {K : Nat → Nat}
    (h : TShows (c.half respond M) S K) : TShows (c.exh respond M) S K := fun n => by
  obtain ⟨mt, hmt, hc, hk⟩ := h (2 * n + c.pend)
  unfold CCfg.half at hmt
  rw [ite_eq_right (by omega), show (2 * n + c.pend - c.pend) / 2 = n by omega] at hmt
  exact ⟨mt, hmt, hc, fun k ha hle => hk k ha (by omega)⟩

/-- Configurations that go on by moves, one to the next, show from each the
acts of all the moves from it. -/
theorem CCfg.tShows_moves (hsil : HooksSilent (Step A) (TraceState N w) d)
    (hone : OneStep respond) (hU : M.Unmarked) {c : Nat → CCfg d N w} {t : Nat → List (Step A)}
    {F : Nat → Nat} (h : ∀ i, CCfg.Move respond M (c i) (c (i + 1)) (t i) (F i)) (i : Nat) :
    TShows ((c i).exh respond M) (TBranch.acts t i)
      (TBranch.deadline t (fun i => (c i).halfFuel (c (i + 1)) (F i)) i) :=
  CCfg.tShows_of_half (TBranch.tShows (fun i => (h i).tStep hsil hone hU) i)

/-- When no later move shows a step, a later configuration shows nothing. -/
theorem CCfg.silent_moves (hsil : HooksSilent (Step A) (TraceState N w) d)
    (hone : OneStep respond) {c : Nat → CCfg d N w} {t : Nat → List (Step A)}
    {F : Nat → Nat} (h : ∀ i, CCfg.Move respond M (c i) (c (i + 1)) (t i) (F i)) :
    GoodBranch.Silent (fun i => (c i).exh respond M) t := fun i ht => by
  obtain ⟨os, hos⟩ := CCfg.Move.silent_seq (HooksSilent.noStep hsil) hone (c := fun j => c (i + j)) (t := fun j => t (i + j))
    (F := fun j => F (i + j)) (fun j => h (i + j)) ht
  refine ⟨i + 1, Nat.le_succ i, fun n mt hx => ?_⟩
  have h₀ := (hos 0).1
  dsimp only at h₀ hx
  rw [Nat.zero_add] at h₀
  generalize c (i + 1) = c₁ at h₀ hx
  cases c₁ with
  | wait => cases h₀
  | run f env os' s =>
    cases h₀
    obtain ⟨s₁, hx⟩ := hx
    rcases program_silent hsil n f env _ s
      (fun c => Module.not_callChain_of_seq (os := os) (fun l => (hos l).2) c 0) _ hx
      (TraceEnd.notStuck_ok _ _ _) with ⟨_, he⟩ | ⟨_, he⟩
    · cases he
      rfl
    · cases he

end

variable {E Ans : Type} [DialectDenote d (TraceM (Step (Act E Ans)) (TraceState N w))]
  {respond : Respond d (TraceM (Step (Act E Ans)) (TraceState N w))} {M : Module d}

/-- A configuration whose run shows a stream at unboundedly many budgets
starts a branch of moves: each configuration shows, at unboundedly many
budgets, the stream after the moves before it. -/
theorem CCfg.good_branch (hsil : HooksSilent (Step (Act E Ans)) (TraceState N w) d)
    (hone : OneStep respond) (hfin : Finite respond) (hU : M.Unmarked) {c₀ : CCfg d N w}
    {T₀ : Nat → Option (Act E Ans)} {K₀ : Nat → Nat} (h : TGood (c₀.exh respond M) T₀ K₀) :
    ∃ (c : Nat → CCfg d N w) (t : Nat → List (Step (Act E Ans))) (F : Nat → Nat)
      (T : Nat → Nat → Option (Act E Ans)) (K : Nat → Nat → Nat), c 0 = c₀ ∧ T 0 = T₀ ∧ K 0 = K₀ ∧
      (∀ i, CCfg.Move respond M (c i) (c (i + 1)) (t i) (F i)) ∧
      GoodBranch (fun i => (c i).exh respond M) t T K := by
  obtain ⟨s, hs₀, hs⟩ := exists_seq_of_step
    (α := CCfg d N w × (Nat → Option (Act E Ans)) × (Nat → Nat) × List (Step (Act E Ans)) × Nat)
    (a₀ := (c₀, T₀, K₀, [], 0))
    (P := fun _ a => TGood (a.1.exh respond M) a.2.1 a.2.2.1)
    (R := fun _ a b => CCfg.Move respond M a.1 b.1 b.2.2.2.1 b.2.2.2.2 ∧
      b.2.1 = Stream.drop a.2.1 (Step.actsOf b.2.2.2.1).length ∧
      b.2.2.1 = Stream.dropK a.2.2.1 (Step.actsOf b.2.2.2.1).length (Step.ticks b.2.2.2.1) ∧
      Stream.Cons a.2.1 (Step.actsOf b.2.2.2.1) ∧
      ∀ x, Stream.Avail a.2.1 (x + (Step.actsOf b.2.2.2.1).length) →
        a.2.2.1 (x + (Step.actsOf b.2.2.2.1).length) < Step.ticks b.2.2.2.1 → x = 0)
    h fun _ a ha => by
      obtain ⟨c₁, t, F, hmv, hg, hc, hst⟩ := CCfg.good_move hsil hone hfin hU ha
      exact ⟨(c₁, _, _, t, F), hg, hmv, rfl, rfl, hc, hst⟩
  exact ⟨fun i => (s i).1, fun i => (s (i + 1)).2.2.2.1, fun i => (s (i + 1)).2.2.2.2,
    fun i => (s i).2.1, fun i => (s i).2.2.1, by simp only [hs₀], by simp only [hs₀],
    by simp only [hs₀], fun i => (hs i).2.1, fun i => (hs i).1, fun i => (hs i).2.2.1,
    fun i => (hs i).2.2.2.1, fun i => (hs i).2.2.2.2.1, fun i => (hs i).2.2.2.2.2⟩

/-- Each configuration of a branch, its stream closed, shows its stream at
every budget, with the deadlines of the moves from it. -/
theorem CCfg.tShows_branch (hsil : HooksSilent (Step (Act E Ans)) (TraceState N w) d)
    (hone : OneStep respond) (hU : M.Unmarked) {c : Nat → CCfg d N w}
    {t : Nat → List (Step (Act E Ans))} {F : Nat → Nat} {T : Nat → Nat → Option (Act E Ans)}
    {K : Nat → Nat → Nat} (h : ∀ i, CCfg.Move respond M (c i) (c (i + 1)) (t i) (F i))
    (hb : GoodBranch (fun i => (c i).exh respond M) t T K) (i : Nat) (hcl : Stream.Closed (T i)) :
    TShows ((c i).exh respond M) (T i)
      (TBranch.deadline t (fun i => (c i).halfFuel (c (i + 1)) (F i)) i) := by
  have hs := CCfg.tShows_moves hsil hone hU h i
  rwa [hb.acts_eq (CCfg.silent_moves hsil hone h) i hcl] at hs

end Koan.CallInteraction
