import Koan.Execution.TraceCalleeDiverge

/-!
# Moves of a branch in blocks

The source of a callback run follows a whole exchange with the world that
the target finishes by one chain of its own moves, so one source step may
follow several target moves. Grouping the target's moves into blocks, from
the move `j k` to the move `j (k + 1)` for an increasing `j`
(`TBranch.blocks`), keeps the acts of the branch (`TBranch.acts_blocks`).
So a source whose steps' acts the target's blocks' refine shows a stream
that the target's refines (`TBranch.acts_isRefinedBy_blocks`).
-/

namespace Koan

variable {A : Type}

/-- The moves of a branch grouped into blocks: the block `k` is the moves
from `j k` to `j (k + 1)`. -/
def TBranch.blocks (t : Nat → List (Step A)) (j : Nat → Nat) (k : Nat) : List (Step A) :=
  TBranch.pre t (j k) (j (k + 1) - j k)

/-- One move of a branch is its moves from it, one of them. -/
theorem TBranch.pre_one (t : Nat → List (Step A)) (j : Nat) : TBranch.pre t j 1 = t j := by
  simp [TBranch.pre]

/-- The moves of a branch, `a` and then `b` more, are the first `a`, then
`b` from where they end. -/
theorem TBranch.pre_add (t : Nat → List (Step A)) :
    ∀ i a b, TBranch.pre t i (a + b) = TBranch.pre t i a ++ TBranch.pre t (i + a) b
  | i, 0, b => by simp [TBranch.pre]
  | i, a + 1, b => by
    rw [Nat.add_right_comm, TBranch.pre, TBranch.pre, pre_add t (i + 1) a b,
      show i + 1 + a = i + (a + 1) by omega, List.append_assoc]

/-- An index that increases at each place increases over each interval. -/
theorem TBranch.le_of_lt_succ {j : Nat → Nat} (hj : ∀ k, j k < j (k + 1)) :
    ∀ a b, j a + b ≤ j (a + b)
  | _, 0 => Nat.le_refl _
  | a, b + 1 => by
    have := le_of_lt_succ hj a b
    have := hj (a + b)
    show j a + (b + 1) ≤ j (a + b + 1)
    omega

/-- The blocks of a branch, from the block `s`, are its moves from the move
`j s`. -/
theorem TBranch.pre_blocks {t : Nat → List (Step A)} {j : Nat → Nat} (hj : ∀ k, j k < j (k + 1)) :
    ∀ m s, TBranch.pre (TBranch.blocks t j) s m = TBranch.pre t (j s) (j (s + m) - j s)
  | 0, s => by simp [TBranch.pre]
  | m + 1, s => by
    rw [TBranch.pre, pre_blocks hj m (s + 1), TBranch.blocks]
    have h₁ := hj s
    have h₂ := TBranch.le_of_lt_succ hj (s + 1) m
    have e := TBranch.pre_add t (j s) (j (s + 1) - j s) (j (s + 1 + m) - j (s + 1))
    rw [show j s + (j (s + 1) - j s) = j (s + 1) by omega] at e
    rw [← e, show s + (m + 1) = s + 1 + m by omega,
      show j (s + 1) - j s + (j (s + 1 + m) - j (s + 1)) = j (s + 1 + m) - j s by omega]

/-- Grouping a branch's moves into blocks keeps its acts. -/
theorem TBranch.acts_blocks {t : Nat → List (Step A)} {j : Nat → Nat} (hj : ∀ k, j k < j (k + 1))
    (s : Nat) : TBranch.acts (TBranch.blocks t j) s = TBranch.acts t (j s) := by
  funext p
  apply Option.ext
  intro a
  constructor
  · intro h
    obtain ⟨m, hm⟩ := TBranch.acts_some h
    rw [TBranch.pre_blocks hj] at hm
    exact TBranch.acts_eq hm
  · intro h
    obtain ⟨m, hm⟩ := TBranch.acts_some h
    have hle := TBranch.le_of_lt_succ hj s m
    obtain ⟨l, hl⟩ : ∃ l, j (s + m) - j s = m + l := ⟨j (s + m) - j s - m, by omega⟩
    have hp := List.IsPrefix.getElem?_some (Step.actsOf_prefix (TBranch.pre_prefix t (j s) m l)) hm
    rw [← hl, ← TBranch.pre_blocks hj] at hp
    exact TBranch.acts_eq hp

/-- Steps whose acts the blocks of a branch refine, one block each, show a
stream that the branch's refines. -/
theorem TBranch.acts_isRefinedBy_blocks [HRefinement A A] {u t : Nat → List (Step A)} {j : Nat → Nat}
    (hj : ∀ k, j k < j (k + 1)) (h : ∀ k, Step.actsOf (u k) ⊑ Step.actsOf (TBranch.blocks t j k)) :
    Stream.IsRefinedBy (TBranch.acts u 0) (TBranch.acts t (j 0)) := by
  rw [← TBranch.acts_blocks hj]
  exact TBranch.acts_isRefinedBy h 0

end Koan
