import Koan.Execution.CallbackFollowStep
import Koan.Execution.CallbackFollowWait
import Koan.Execution.CallbackFollowFramed

/-!
# The source allows every stream that the target shows

A target's guarded frame that shows a closed stream at unboundedly many
budgets (`TGood`) starts a branch of moves (`CCfg.good_branch`). The source follows it by dependent
choice (`exists_seq_of_step`): at each of its configurations it follows the
target's configuration `j` by a chain of moves to one that the guard pairs
with a later configuration `j'` (`Setting.stepFrame`, `Setting.stepWait`),
or it allows the target's stream from there, and so from the start
(`CCfg.Allows.lift`). If it never allows the stream, its chains show, at
every budget, a stream that the target's blocks of moves refine
(`TBranch.acts_isRefinedBy_blocks`), which is the target's stream: the
source allows it all the same (`Setting.allows`).
-/

namespace Koan.CallbackWorld

open Memory CallInteraction

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d]
  [DialectCall d] [DialectEffects d] [DialectTrace d] [DialectValidation d]
  [TyRefinement d.Ty] [TyPointers d.Ty] {N : Type} [DecidableEq N]
  {lay : N → MemLayout} {names : Nat → N} {ρ : DialectEffects.Mem d → N} {items : RunItems}
  {surface : Surface d (DialectTrace.Event d) (DialectTrace.Answer d)} {access : Permissions d}
  {G : Guarded d N (unitsOf lay)} {atCall : ReplacedAt d N (unitsOf lay)}
  {gate : PhasesAt d N (unitsOf lay)} {src tgt : Module d} {rename : Func d → Func d}
  {eligible : Func d → Prop}

/-- A source frame that the guard pairs with a target's frame allows every
closed stream that the target's frame shows at unboundedly many budgets. -/
theorem Setting.allows
    (hs : Setting lay names ρ items surface access G atCall gate src tgt rename eligible)
    {f : Func d} {env env' : Env d} {os : List (Operation d)} {s s' : TraceState N (unitsOf lay)}
    (hc : CCfg.Guard G gate (.run f env os s) (.run f env' os s'))
    (hx : Framed lay ρ items eligible (.run f env os s))
    {T : Nat → Option (Acts d)} {K : Nat → Nat} (hcl : Stream.Closed T)
    (h : letI := markedOps (d := d) lay ρ items
      TGood (CCfg.exh (markedResponse (d := d) lay names surface access) tgt (.run f env' os s'))
        T K) :
    letI := markedOps (d := d) lay ρ items
    CCfg.Allows (markedResponse (d := d) lay names surface access) src (.run f env os s) T := by
  classical
  letI := markedOps (d := d) lay ρ items
  let response := markedResponse (d := d) lay names surface access
  obtain ⟨cs, ts, Fs, Ts, Ks, hc0, hT0, -, hmv, hb⟩ :=
    CCfg.good_branch hs.hooks.silent hs.hone hs.hfin h
  have hcl' : ∀ i, Stream.Closed (Ts i) := fun i => by
    have := hb.stream_eq 0 i
    rw [Nat.zero_add] at this
    rw [this, hT0]
    exact hcl.drop _
  have hshow : ∀ i, ∃ K, TShows (CCfg.exh response tgt (cs i)) (Ts i) K :=
    fun i => ⟨_, CCfg.tShows_branch hs.hooks.silent hs.hone hmv hb i (hcl' i)⟩
  have hcat : ∀ j m, Ts j = Stream.cat (Step.actsOf (TBranch.pre ts j m)) (Ts (j + m)) :=
    fun j m => by
      rw [hb.stream_eq j m]
      exact Stream.eq_cat (hb.cons_pre m j)
  refine Classical.byContradiction fun hno => ?_
  obtain ⟨sq, hsq0, hsq⟩ := exists_seq_of_step
    (α := CCfg d N (unitsOf lay) × List (Step (Acts d)) × Nat × Nat)
    (a₀ := (.run f env os s, [], 0, 0))
    (P := fun _ a => CCfg.Guard G gate a.1 (cs a.2.2.2) ∧ Framed lay ρ items eligible a.1 ∧
      Unfinished lay names ρ items surface access tgt cs ts a.2.2.2 ∧
      ¬ CCfg.Allows response src a.1 (Ts a.2.2.2))
    (R := fun _ a b => CCfg.Moves response src a.1 b.1 b.2.1 b.2.2.1 ∧ a.2.2.2 < b.2.2.2 ∧
      Step.actsOf b.2.1 ⊑ Step.actsOf (TBranch.pre ts a.2.2.2 (b.2.2.2 - a.2.2.2)))
    ⟨hc0 ▸ hc, hx, Unfinished.run hc0, hT0 ▸ hno⟩ fun _ a ⟨hg, hfr, hu, hna⟩ => by
      have hstep : Followed lay names ρ items surface access G gate src tgt eligible cs ts Ts
          a.2.2.2 a.1 := by
        cases hj : cs a.2.2.2 with
        | run f' env₁ os' s₁ => exact hs.stepFrame hmv hshow hcl' hcat hj hg hfr
        | wait f' env₁ o' os' name ts₀ phase s₁ => exact hs.stepWait hmv hshow hcl' hcat hj hg hu
        | framed f' env₁ o' os' name ts₀ as slots phase s₁ =>
          exact hs.stepFramed hmv hshow hcl' hcat hj hg hu
      rcases hstep with hal | ⟨y, t, H, j', hlt, hm, hgd, hfy, huy, hact⟩
      · exact absurd hal hna
      · refine ⟨(y, t, H, j'), ⟨hgd, hfy, huy, fun hal => hna ?_⟩, hm, hlt, hact⟩
        rw [hcat a.2.2.2 (j' - a.2.2.2), show a.2.2.2 + (j' - a.2.2.2) = j' by omega]
        exact CCfg.Allows.lift hs.hooks.silent hs.hone hm hact hal
  have hsh := CCfg.tShows_of_half (TBranch.tShows (R := fun k => (sq k).1.half response src)
    (t := fun k => (sq (k + 1)).2.1) (F := fun k => (sq (k + 1)).2.2.1)
    (fun k => (hsq k).2.1.tStep hs.hooks.silent hs.hone) 0)
  simp only [hsq0] at hsh
  refine hno (.inr ⟨_, _, hsh, ?_⟩)
  have hblocks := TBranch.acts_isRefinedBy_blocks (u := fun k => (sq (k + 1)).2.1) (t := ts)
    (j := fun k => (sq k).2.2.2) (fun k => (hsq k).2.2.1) (fun k => (hsq k).2.2.2)
  simp only [hsq0] at hblocks
  rw [← hT0, ← hb.acts_eq (CCfg.silent_moves hs.hooks.silent hs.hone hmv) 0 (hT0 ▸ hcl)]
  exact hblocks

end Koan.CallbackWorld
