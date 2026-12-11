import Koan.Execution.CallbackFollowSetting
import Koan.Execution.TraceBlocks

/-!
# The source follows the target's frame by a block of moves

At a guarded pair of frames the source follows the target's next move
(`Setting.stepFrame`): an op by its own rule or a jump
(`CCfg.Guard.stepDenote`, `CCfg.Guard.stepGoto`), an entry that never returns
(`Conditions.stepEnter`, `Conditions.stepTail`), a call that returns
(`CCfg.Guard.stepReturned`), or a request. A request whose exchange the
target's branch finishes is followed with the whole exchange, as one call
that returns, and the source skips the target's moves up to the finish.
A request whose exchange never finishes is followed by the source's request
(`Conditions.stepRequest`), and the target's branch does not finish the
exchange from the waiting pair (`Unfinished`).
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

/-- The target's branch does not finish, from its configuration `j`, the
exchange that it waits on there. -/
def Unfinished (lay : N → MemLayout) (names : Nat → N) (ρ : DialectEffects.Mem d → N)
    (items : RunItems) (surface : Surface d (DialectTrace.Event d) (DialectTrace.Answer d))
    (access : Permissions d) (tgt : Module d) (cs : Nat → CCfg d N (unitsOf lay))
    (ts : Nat → List (Step (Acts d))) (j : Nat) : Prop :=
  letI := markedOps (d := d) lay ρ items
  ¬ ∃ m, CCfg.Answers (markedResponse (d := d) lay names surface access) tgt (cs j) (cs (j + m))
    (TBranch.pre ts j m)

/-- A frame finishes no exchange. -/
theorem Unfinished.run {cs : Nat → CCfg d N (unitsOf lay)} {ts : Nat → List (Step (Acts d))}
    {j : Nat} {f : Func d} {env : Env d} {os : List (Operation d)} {s : TraceState N (unitsOf lay)}
    (h : cs j = .run f env os s) : Unfinished lay names ρ items surface access tgt cs ts j := by
  rintro ⟨m, hA⟩
  rw [h] at hA
  cases hA

/-- What the source does at the target's configuration `j`: it allows the
target's stream from there, or follows by a chain of moves to a source
configuration that the guard pairs with a later configuration `j'` of the
target's branch, whose acts the target's moves between them refine. -/
def Followed (lay : N → MemLayout) (names : Nat → N) (ρ : DialectEffects.Mem d → N)
    (items : RunItems) (surface : Surface d (DialectTrace.Event d) (DialectTrace.Answer d))
    (access : Permissions d) (G : Guarded d N (unitsOf lay)) (gate : PhasesAt d N (unitsOf lay))
    (src tgt : Module d) (eligible : Func d → Prop) (cs : Nat → CCfg d N (unitsOf lay))
    (ts : Nat → List (Step (Acts d))) (Ts : Nat → Nat → Option (Acts d)) (j : Nat)
    (x : CCfg d N (unitsOf lay)) : Prop :=
  letI := markedOps (d := d) lay ρ items
  let response := markedResponse (d := d) lay names surface access
  CCfg.Allows response src x (Ts j) ∨
    ∃ y t H j', j < j' ∧ CCfg.Moves response src x y t H ∧ CCfg.Guard G gate y (cs j') ∧
      Framed lay ρ items eligible y ∧ Unfinished lay names ρ items surface access tgt cs ts j' ∧
      Step.actsOf t ⊑ Step.actsOf (TBranch.pre ts j (j' - j))

/-- A move of the source to a configuration that the guard pairs with the
target's next one follows. -/
theorem Followed.next {cs : Nat → CCfg d N (unitsOf lay)} {ts : Nat → List (Step (Acts d))}
    {Ts : Nat → Nat → Option (Acts d)} {j : Nat} {x y : CCfg d N (unitsOf lay)}
    {t : List (Step (Acts d))} {H : Nat}
    (hm : letI := markedOps (d := d) lay ρ items
      CCfg.Moves (markedResponse (d := d) lay names surface access) src x y t H)
    (hg : CCfg.Guard G gate y (cs (j + 1))) (hy : Framed lay ρ items eligible y)
    (hu : Unfinished lay names ρ items surface access tgt cs ts (j + 1))
    (ht : Step.actsOf t ⊑ Step.actsOf (ts j)) :
    Followed lay names ρ items surface access G gate src tgt eligible cs ts Ts j x :=
  .inr ⟨y, t, H, j + 1, Nat.lt_succ_self j, hm, hg, hy, hu, by
    rwa [Nat.add_sub_cancel_left, TBranch.pre_one]⟩

end Koan.CallbackWorld
