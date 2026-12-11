import Koan.Execution.CallbackFollowFrame

/-!
# The source's step at a guarded waiting pair

`Setting.stepWait` follows the target's move from a guarded waiting pair:
the target's branch does not finish the exchange there (`Unfinished`), so
the move is a callback that returns (`Conditions.stepBack`) or one that
never does (`Conditions.stepCallback`).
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

/-- At a guarded waiting pair whose exchange the target's branch does not
finish, the source follows the target's move. -/
theorem Setting.stepWait [TraceHooksDefault d]
    (hs : Setting lay names ρ items surface access G atCall gate src tgt rename eligible)
    {cs : Nat → CCfg d N (unitsOf lay)} {ts : Nat → List (Step (Acts d))} {Fs : Nat → Nat}
    {Ts : Nat → Nat → Option (Acts d)}
    (hmv : letI := markedOps (d := d) lay ρ items
      ∀ i, CCfg.Move (markedResponse (d := d) lay names surface access) tgt (cs i) (cs (i + 1))
        (ts i) (Fs i))
    (hshow : letI := markedOps (d := d) lay ρ items
      ∀ i, ∃ K, TShows (CCfg.exh (markedResponse (d := d) lay names surface access) tgt (cs i))
        (Ts i) K)
    (hcl : ∀ i, Stream.Closed (Ts i))
    (hcat : ∀ j m, Ts j = Stream.cat (Step.actsOf (TBranch.pre ts j m)) (Ts (j + m)))
    {j : Nat} {x : CCfg d N (unitsOf lay)} {f : Func d} {env' : Env d} {o : Operation d}
    {os : List (Operation d)} {name : Name} {ts₀ : List d.Ty} {phase' : CallBoundary d}
    {s' : TraceState N (unitsOf lay)} (hj : cs j = .wait f env' o os name ts₀ phase' s')
    (hg : CCfg.Guard G gate x (cs j)) (hu : Unfinished lay names ρ items surface access tgt cs ts j) :
    Followed lay names ρ items surface access G gate src tgt eligible cs ts Ts j x := by
  letI := markedOps (d := d) lay ρ items
  let response := markedResponse (d := d) lay names surface access
  have hcat1 : Ts j = Stream.cat (Step.actsOf (ts j)) (Ts (j + 1)) := by
    rw [hcat j 1, TBranch.pre_one]
  have hmvj := hmv j
  rw [hj] at hmvj hg
  cases hg with
  | wait hf henv hop hrest hdecl htypes gateAt =>
  rename_i f₀ env o₀ os₀ name₀ tsx phase s
  subst f₀ o₀ os₀ name₀ tsx
  have hguard : CCfg.Guard G gate (.wait f env o os name ts₀ phase s)
      (.wait f env' o os name ts₀ phase' s') := .wait rfl henv rfl rfl rfl rfl gateAt
  have lift : ∀ {t' : List (Step (Acts d))}, ts j = t' →
      CCfg.Allows response src (.wait f env o os name ts₀ phase s)
        (Stream.cat (Step.actsOf t') (Ts (j + 1))) →
      Followed lay names ρ items surface access G gate src tgt eligible cs ts Ts j
        (.wait f env o os name ts₀ phase s) := fun ht hal => .inl (by rw [hcat1, ht]; exact hal)
  have showsNext : ∀ {c : CCfg d N (unitsOf lay)}, cs (j + 1) = c →
      ∃ K, TShows (CCfg.exh response tgt c) (Ts (j + 1)) K := fun h => h ▸ hshow (j + 1)
  generalize hc1 : cs (j + 1) = c1 at hmvj
  generalize htj : ts j = tj at hmvj
  generalize hFj : Fs j = Fj at hmvj
  cases hmvj with
  | finish hr hty hlen =>
    exact (hu ⟨1, by rw [hj, hc1, TBranch.pre_one, htj]; exact .finish hr hty hlen⟩).elim
  | back hr hen =>
    rcases hs.guards.stepBack lay names ρ items surface access hs.tables hs.mono hs.bodies hs.refl
        hguard hr hen (Ts (j + 1)) with hal | ⟨c₁, t, F, hmove, hgd, hact⟩
    · exact lift htj hal
    · have hfr : Framed lay ρ items eligible c₁ := by
        cases hgd
        exact Framed.wait
      refine Followed.next (.single hmove) (by rw [hc1]; exact hgd) hfr ?_ (htj ▸ hact)
      rintro ⟨m, hA⟩
      rw [hc1] at hA
      refine hu ⟨m + 1, ?_⟩
      rw [hj, show j + (m + 1) = j + 1 + m by omega,
        show TBranch.pre ts j (m + 1) = ts j ++ TBranch.pre ts (j + 1) m from rfl, htj]
      exact .back hr hen hA
  | callback hr hen =>
    obtain ⟨K, hK⟩ := showsNext hc1
    rcases hs.guards.stepCallback lay names ρ items surface access hs.tables hs.mono hs.boxes hs.refl
        hs.hone hs.unmarked hguard hr hen hK (hcl (j + 1)) with
      hal | ⟨c₁, t, F, hmove, hgd, hact, hcalled⟩
    · exact lift htj hal
    · exact Followed.next (.single hmove) (by rw [hc1]; exact hgd) (hs.framed_guard hgd hcalled hen)
        (Unfinished.run hc1) (htj ▸ hact)

end Koan.CallbackWorld
