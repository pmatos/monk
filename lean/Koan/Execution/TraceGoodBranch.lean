import Koan.Execution.TraceTargetBranch

/-!
# A branch of runs that shows its stream

Runs that go on one to the next, each showing at unboundedly many budgets the
stream after the traces before it (`GoodBranch`), show all of the stream when
they do not go silent (`GoodBranch.exhaustive`, `GoodBranch.acts_eq`). This is
the part of `Koan.Execution.TraceTargetBranch` that does not depend on what a
configuration is. A run with callbacks uses it (`Koan.Execution.CallbackBranch`).
-/

namespace Koan

variable {A : Type}

/-- Runs `R i`, each going on after the marked trace `t i` to the next, each
showing the stream `T i` with the deadlines `K i` at unboundedly many budgets,
the next stream and deadlines being those after `t i`, which shows the stream's
first acts, and each deadline after them at least its steps. -/
structure GoodBranch (R : Nat → Nat → List (Step A) → Prop) (t : Nat → List (Step A))
    (T : Nat → Nat → Option A) (K : Nat → Nat → Nat) : Prop where
  good : ∀ i, TGood (R i) (T i) (K i)
  stream : ∀ i, T (i + 1) = Stream.drop (T i) (Step.actsOf (t i)).length
  deadline : ∀ i, K (i + 1) = Stream.dropK (K i) (Step.actsOf (t i)).length (Step.ticks (t i))
  cons : ∀ i, Stream.Cons (T i) (Step.actsOf (t i))
  steps : ∀ i x, Stream.Avail (T i) (x + (Step.actsOf (t i)).length) →
    K i (x + (Step.actsOf (t i)).length) < Step.ticks (t i) → x = 0

/-- When no later trace of the branch shows a step, some later run shows
nothing. -/
def GoodBranch.Silent (R : Nat → Nat → List (Step A) → Prop) (t : Nat → List (Step A)) : Prop :=
  ∀ i, (∀ j, Step.ticks (t (i + j)) = 0) → ∃ j, i ≤ j ∧ ∀ n mt, R j n mt → mt = []

namespace GoodBranch

variable {R : Nat → Nat → List (Step A) → Prop} {t : Nat → List (Step A)}
  {T : Nat → Nat → Option A} {K : Nat → Nat → Nat}

/-- The stream of a configuration of the branch is the first one's after the
acts of the moves before it. -/
theorem stream_eq (hb : GoodBranch R t T K) (i : Nat) :
    ∀ j, T (i + j) = Stream.drop (T i) (Step.actsOf (TBranch.pre t i j)).length
  | 0 => by funext x; simp [Stream.drop, TBranch.pre, Step.actsOf]
  | j + 1 => by
    rw [← Nat.add_assoc, hb.stream, stream_eq hb i j, TBranch.pre_succ]
    funext x
    simp only [Stream.drop, Step.actsOf, List.flatMap_append, List.length_append]
    rw [Nat.add_assoc, Nat.add_comm (List.flatMap _ (t (i + j))).length]

/-- The moves of the branch from a configuration show acts of its stream. -/
theorem cons_pre (hb : GoodBranch R t T K) :
    ∀ j i, Stream.Cons (T i) (Step.actsOf (TBranch.pre t i j))
  | 0, _ => fun _ _ h => by simp [TBranch.pre, Step.actsOf] at h
  | j + 1, i => by
    have e : Step.actsOf (TBranch.pre t i (j + 1)) =
        Step.actsOf (t i) ++ Step.actsOf (TBranch.pre t (i + 1) j) := by
      simp [TBranch.pre, Step.actsOf]
    rw [e]
    exact (hb.cons i).append (hb.stream i ▸ cons_pre hb j (i + 1))

/-- The moves of the branch show all of the stream: each act of a
configuration's stream is shown by some moves from it. -/
theorem exhaustive (hb : GoodBranch R t T K) (hs : GoodBranch.Silent R t) (i : Nat) {p : Nat} (hp : Stream.Avail (T i) (p + 1)) :
    ∃ j, p < (Step.actsOf (TBranch.pre t i j)).length := by
  refine Classical.byContradiction fun hno => ?_
  have hA : ∀ j, (Step.actsOf (TBranch.pre t i j)).length ≤ p := fun j =>
    Nat.le_of_not_lt fun hlt => hno ⟨j, hlt⟩
  have hAsucc : ∀ j, (Step.actsOf (TBranch.pre t i (j + 1))).length =
      (Step.actsOf (TBranch.pre t i j)).length + (Step.actsOf (t (i + j))).length := fun j => by
    rw [TBranch.pre_succ, Step.actsOf_append, List.length_append]
  have hJsucc : ∀ j, Step.ticks (TBranch.pre t i (j + 1)) =
      Step.ticks (TBranch.pre t i j) + Step.ticks (t (i + j)) := fun j => by
    rw [TBranch.pre_succ, Step.ticks_append]
  -- The deadline of the next act falls by each move's steps, never below them.
  have hdl : ∀ j, Step.ticks (TBranch.pre t i j) ≤ K i (p + 1) ∧
      K (i + j) (p + 1 - (Step.actsOf (TBranch.pre t i j)).length) =
        K i (p + 1) - Step.ticks (TBranch.pre t i j) := by
    intro j
    induction j with
    | zero => simp [TBranch.pre, Step.ticks, Step.actsOf]
    | succ j ih =>
      have ha := hA (j + 1)
      rw [hAsucc] at ha ⊢
      rw [hJsucc, ← Nat.add_assoc, hb.deadline]
      simp only [Stream.dropK]
      have hx : p + 1 - ((Step.actsOf (TBranch.pre t i j)).length +
          (Step.actsOf (t (i + j))).length) + (Step.actsOf (t (i + j))).length =
          p + 1 - (Step.actsOf (TBranch.pre t i j)).length := by omega
      rw [hx, ih.2]
      have havail : Stream.Avail (T (i + j)) (p + 1 - ((Step.actsOf (TBranch.pre t i j)).length +
          (Step.actsOf (t (i + j))).length) + (Step.actsOf (t (i + j))).length) := by
        rw [hx, hb.stream_eq i j]
        intro q hq
        exact hp _ (by omega)
      have hnlt : ¬ K (i + j) (p + 1 - ((Step.actsOf (TBranch.pre t i j)).length +
          (Step.actsOf (t (i + j))).length) + (Step.actsOf (t (i + j))).length) <
          Step.ticks (t (i + j)) := fun hlt => by
        have := hb.steps (i + j) _ havail hlt
        omega
      rw [hx, ih.2] at hnlt
      constructor <;> omega
  -- So, from some move on, the moves show no step.
  have hev : ∃ j₀, ∀ j, j₀ ≤ j → Step.ticks (t (i + j)) = 0 := by
    refine Classical.byContradiction fun hne => ?_
    have hun : ∀ q, ∃ j, q ≤ Step.ticks (TBranch.pre t i j) := by
      intro q
      induction q with
      | zero => exact ⟨0, Nat.zero_le _⟩
      | succ q ih =>
        obtain ⟨j, hj⟩ := ih
        obtain ⟨j', hj'⟩ := Classical.not_forall.1 (fun h' => hne ⟨j, h'⟩)
        obtain ⟨hle, hpos⟩ : j ≤ j' ∧ Step.ticks (t (i + j')) ≠ 0 := by
          by_cases hle : j ≤ j'
          · exact ⟨hle, fun h0 => hj' fun _ => h0⟩
          · exact absurd (fun h => absurd h hle) hj'
        refine ⟨j' + 1, ?_⟩
        rw [hJsucc]
        obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hle
        have := (Step.actsOf_prefix (TBranch.pre_prefix t i j l)).length_le
        have hmono : Step.ticks (TBranch.pre t i j) ≤ Step.ticks (TBranch.pre t i (j + l)) := by
          obtain ⟨r, hr⟩ := TBranch.pre_prefix t i j l
          rw [← hr, Step.ticks_append]
          exact Nat.le_add_right _ _
        omega
    obtain ⟨j, hj⟩ := hun (K i (p + 1) + 1)
    have := (hdl j).1
    omega
  obtain ⟨j₀, hj₀⟩ := hev
  -- So no later path shows an act, though one shows the next within its deadline.
  obtain ⟨j₁, hj₁, hsil⟩ := hs (i + j₀) fun j => by rw [Nat.add_assoc]; exact hj₀ _ (by omega)
  obtain ⟨j₂, rfl⟩ := Nat.exists_eq_add_of_le hj₁
  replace hsil : ∀ n mt, R (i + (j₀ + j₂)) n mt → mt = [] := by rwa [← Nat.add_assoc]
  generalize j₀ + j₂ = j₀ at hsil
  have hk : 0 < p + 1 - (Step.actsOf (TBranch.pre t i j₀)).length := by have := hA j₀; omega
  obtain ⟨n, -, mt, hx, -, hsee⟩ := hb.good (i + j₀) (p + 1 - (Step.actsOf (TBranch.pre t i j₀)).length) 0
  obtain rfl := hsil _ _ hx
  have havail : Stream.Avail (T (i + j₀)) (p + 1 - (Step.actsOf (TBranch.pre t i j₀)).length) := by
    rw [hb.stream_eq i j₀]
    intro q hq
    exact hp _ (by omega)
  have := hsee _ (Nat.le_refl _) havail
  have h0 : Step.actsOf (Step.upTo (K (i + j₀) (p + 1 - (Step.actsOf (TBranch.pre t i j₀)).length))
      ([] : List (Step A))) = [] := by simp [Step.upTo, Step.actsOf]
  rw [h0] at this
  simp only [List.length_nil] at this
  omega

/-- The acts of the moves of the branch from a configuration, its stream
closed, are its stream. -/
theorem acts_eq (hb : GoodBranch R t T K) (hs : GoodBranch.Silent R t) (i : Nat) (hcl : Stream.Closed (T i)) : TBranch.acts t i = T i := by
  funext p
  cases hp : T i p with
  | none =>
    cases ha : TBranch.acts t i p with
    | none => rfl
    | some a =>
      obtain ⟨j, hj⟩ := TBranch.acts_some ha
      rw [hb.cons_pre j i p a hj] at hp
      cases hp
  | some a =>
    obtain ⟨j, hj⟩ := hb.exhaustive hs i (hcl.avail hp)
    obtain ⟨b, hb'⟩ : ∃ b, (Step.actsOf (TBranch.pre t i j))[p]? = some b :=
      ⟨_, List.getElem?_eq_getElem hj⟩
    rw [TBranch.acts_eq hb', ← hb.cons_pre j i p b hb', hp]

end GoodBranch

end Koan
