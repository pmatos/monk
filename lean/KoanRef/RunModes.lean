import KoanRef.MachineTree
import KoanRef.MachineSpace

/-!
`koan-ref run` walks the spec's tree of a run in one of three modes, the spec's
`Gpu.scripted`, `Gpu.exhaustive` and `Gpu.sampled`
(`docs/decisions/koan-ref-command-line.md#koan-ref-run`). Each of them builds the
tree with `Func.runOps`, which takes stack per step and per level of calls, and
`ChoiceTree.sample` and `ChoiceTree.explore` add stack per choice. Here, each
mode walks the states of `KoanRef.Machine` instead, which carry the memories of
the run (`docs/decisions/koan-ref-memory.md#the-modes-run-with-memory`), in
loops whose recursive calls are tail calls: `Machine.advance` takes the steps
between two choices, scripted and sampled modes keep what they have read or
drawn in an accumulator, and exhaustive mode keeps the states it has still to
explore, and each choice's values it has still to visit, on a work list, in the
order that the spec visits them. So no mode takes stack per step, per level of
calls or per choice.

`Machine.scriptedWith_eq`, `Machine.exhaustiveWith_eq` and
`Machine.sampledWith_eq` (`KoanRef.MachineModes`) prove, for every dialect and
every way `fin` of seeing a return, that each mode by the machine gives what
the spec's walk of the run's tree gives, from `Machine.advance_tree`, and
`Machine.scripted_eq`, `Machine.exhaustive_eq` and `Machine.sampled_eq` do so
for the tree that sees a return as its values, the spec's `Func.memTree`.
`KoanRef.Run` registers the three in place of the core dialect's modes with
`@[csimp]`, and the modes that see a return at its end, before `koan-ref
run`'s code, since only `koan-ref`'s command line may name the core
dialect here (ADR-2026-10-30-1450, ADR-2026-11-03-0600,
`docs/decisions/koan-ref-fast-paths.md#running`).
-/

namespace KoanRef

open Koan Memory

namespace Machine

variable {ε α : Type}

/-- The size of a tree: each leaf counts 1, each choice 2 and each edge
from a choice to one of its subtrees 1. -/
def treeSize : ChoiceTree ε α → Nat
  | .choose w _ k => ((ChoiceTree.allBits w).map fun b => treeSize (k b) + 1).sum + 2
  | _ => 1

theorem le_sum_of_mem : ∀ {l : List Nat} {x : Nat}, x ∈ l → x ≤ l.sum
  | _ :: _, _, .head _ => by simp only [List.sum_cons]; omega
  | _ :: _, _, .tail _ h => by have := le_sum_of_mem h; simp only [List.sum_cons]; omega

theorem treeSize_lt {w : Nat} {c : ChoiceKind} (k : BitVec w → ChoiceTree ε α) (b : BitVec w) :
    treeSize (k b) < treeSize (.choose w c k) := by
  have := le_sum_of_mem (List.mem_map.2 ⟨b, ChoiceTree.mem_allBits b, rfl⟩ :
    treeSize (k b) + 1 ∈ (ChoiceTree.allBits w).map fun b => treeSize (k b) + 1)
  simp only [treeSize]
  omega

theorem treeSize_pos : ∀ t : ChoiceTree ε α, 0 < treeSize t
  | .choose .. | .pure _ | .ub _ | .noOutcome _ => by simp only [treeSize]; omega

/-- One step of a choice walker over states of type `H`. -/
inductive Visit (H ε α : Type) where
  | leaf (l : ChoiceTree.Leaf ε α)
  | choose (w : Nat) (kind : ChoiceKind) (next : BitVec w → H)

def Visit.tree (denote : H → ChoiceTree ε α) : Visit H ε α → ChoiceTree ε α
  | .leaf l => leafTree l
  | .choose w kind k => .choose w kind fun b => denote (k b)

/-- The stateful machine and the already suspended scripted tree share the
same constant-stack choice walkers. A step must preserve its tree. -/
structure Walker (H ε α : Type) where
  meaning : H → ChoiceTree ε α
  next : H → Visit H ε α
  sound : ∀ s, (next s).tree meaning = meaning s

/-- View the next leaf or choice of an existing tree. -/
def Walker.ofTree : Walker (ChoiceTree ε α) ε α where
  meaning := id
  next
    | .pure a => .leaf (.ok a)
    | .ub r => .leaf (.ub r)
    | .noOutcome e => .leaf (.noOutcome e)
    | .choose w kd k => .choose w kd k
  sound := fun s => by cases s <;> rfl

section Memory

variable {d : Dialect} [TyDenote d.Ty] [DialectSignature d] [DecidableEq d.Ty] [DialectCall d]
  {N : Type} [DecidableEq N] {unit : N → Nat}
  [DialectDenote d (StateT (Memories N unit) (ChoiceTree ε))]
  [HooksDefault d (StateT (Memories N unit) (ChoiceTree ε))] (M : Module d)

local notation "Mems" => Memories N unit

variable {R : Type} (fin : List (DVal d) → Memories N unit → R)

/-- The memory machine presents its states to the same walkers. -/
def memoryWalker : Walker (Cur d ε Mems × List (Frame d)) ε (Except Stuck (Result R)) where
  meaning s := tree M fin s.1 s.2
  next s := match advance M fin s.1 s.2 with
    | .leaf l => .leaf l
    | .choose w kd k => .choose w kd k
  sound s := by
    have h := advance_tree (M := M) fin s.1 s.2
    cases eq : advance M fin s.1 s.2 <;> rw [eq] at h <;> exact h

end Memory

variable {H : Type} (walker : Walker H ε α)

theorem Walker.tree_of_choose {s : H} {w : Nat} {kd : ChoiceKind} {k : BitVec w → H}
    (h : walker.next s = .choose w kd k) : walker.meaning s = .choose w kd fun b => walker.meaning (k b) := by
  rw [← walker.sound s, h]; rfl

theorem Walker.tree_of_leaf {s : H} {l : ChoiceTree.Leaf ε α} (h : walker.next s = .leaf l) :
    walker.meaning s = leafTree l := by rw [← walker.sound s, h]; rfl

/-! # Scripted mode -/

set_option wf.preprocess false in
/-- Scripted mode from a state, after `made` choices: the spec's
`ChoiceTree.script` on the state's tree. -/
def scriptFrom {σ : Type} (read : (w : Nat) → σ → Option (BitVec w))
    (s : H) (cs : List σ) (made : Nat) :
    Except (ChoiceTree.Misfit σ) (ChoiceTree.Leaf ε α × Nat) :=
  match walker.next s, cs with
  | .leaf l, cs => (leafTree l).script read cs made
  | .choose w _ _, [] => .error (.short made w)
  | .choose w _ k, x :: cs => match read w x with
    | some b => scriptFrom read (k b) cs (made + 1)
    | none => .error (.unread made w x)
termination_by cs.length
decreasing_by simp

theorem scriptFrom_eq {σ : Type} (read : (w : Nat) → σ → Option (BitVec w))
    (s : H) (cs : List σ) (made : Nat) :
    scriptFrom walker read s cs made = (walker.meaning s).script read cs made := by
  fun_induction scriptFrom walker read s cs made with
  | case1 s made l cs h => rw [walker.tree_of_leaf h]
  | case2 s made w c k h => rw [walker.tree_of_choose h]; rfl
  | case3 s made w c k x cs h b hb ih => rw [ih, walker.tree_of_choose h, ChoiceTree.script, hb]
  | case4 s made w c k x cs h hb => rw [walker.tree_of_choose h, ChoiceTree.script, hb]

/-! # Sampled mode -/

theorem sample_leafTree {γ : Type} (draw : (w : Nat) → γ → BitVec w × γ) (l : ChoiceTree.Leaf ε α) (g : γ) :
    (leafTree l).sample draw g = (l, []) := by
  cases l <;> rfl

/-- Sampled mode from a state, with the values drawn so far in `acc`, the
last first: the spec's `ChoiceTree.sample` on the state's tree, after
them. -/
def sampleFrom {γ : Type} (draw : (w : Nat) → γ → BitVec w × γ)
    (s : H) (g : γ) (acc : List ChoiceTree.Chosen) :
    ChoiceTree.Leaf ε α × List ChoiceTree.Chosen :=
  match _h : walker.next s with
  | .leaf l => (l, acc.reverse)
  | .choose w _ k =>
    let dr := draw w g
    sampleFrom draw (k dr.1) dr.2 (⟨w, dr.1⟩ :: acc)
termination_by treeSize (walker.meaning s)
decreasing_by rw [walker.tree_of_choose _h]; exact treeSize_lt (fun b => walker.meaning (k b)) _

theorem sampleFrom_eq {γ : Type} (draw : (w : Nat) → γ → BitVec w × γ)
    (s : H) (g : γ) (acc : List ChoiceTree.Chosen) :
    sampleFrom walker draw s g acc =
      (((walker.meaning s).sample draw g).1, acc.reverse ++ ((walker.meaning s).sample draw g).2) := by
  fun_induction sampleFrom walker draw s g acc with
  | case1 s g acc l h => rw [walker.tree_of_leaf h, sample_leafTree]; simp
  | case2 s g acc w c k h dr ih => rw [ih, walker.tree_of_choose h]; simp [ChoiceTree.sample, dr]

/-! # Exhaustive mode -/

section Collect

variable {β γ : Type}

theorem collect_acc (g : β → Option (List γ)) :
    ∀ (xs : List β) (acc : List γ),
      ChoiceTree.collect g xs acc = (ChoiceTree.collect g xs []).map (acc.reverse ++ ·)
  | [], acc => by simp [ChoiceTree.collect]
  | x :: xs, acc => by
    simp only [ChoiceTree.collect]
    split
    · rename_i l _
      rw [collect_acc g xs (l.reverseAux acc), collect_acc g xs (l.reverseAux [])]
      simp [List.reverseAux_eq, Option.map_map, Function.comp_def]
    · rfl

theorem collect_map_list (g : β → Option (List γ)) (φ : γ → γ) :
    ∀ (xs : List β) (acc : List γ),
      ChoiceTree.collect (fun x => (g x).map (List.map φ)) xs (acc.map φ) =
        (ChoiceTree.collect g xs acc).map (List.map φ)
  | [], acc => by simp [ChoiceTree.collect]
  | x :: xs, acc => by
    simp only [ChoiceTree.collect]
    cases hg : g x with
    | none => rfl
    | some l =>
      simp only [Option.map_some]
      rw [← collect_map_list g φ xs (l.reverseAux acc)]
      simp [List.reverseAux_eq]

end Collect

/-- Each leaf of a path that has made `made` choices more, with the
choices counted. -/
def shift (made : Nat) : ChoiceTree.Leaf ε α × Nat → ChoiceTree.Leaf ε α × Nat := fun p => (p.1, p.2 + made)

/-- An entry of exhaustive mode's work list: a state to explore, with its
choice budget and the choices made before it, or the values of a choice
still to visit, with the budget and the count of choices that the state
after each of them starts from. -/
inductive Work (H : Type) where
  | state (s : H) (budget made : Nat)
  | values (w : Nat) (k : BitVec w → H) (bs : List (BitVec w))
      (budget made : Nat)

/-- What exhaustive mode gives for a state, with its choice budget and the
choices made before it: the spec's `ChoiceTree.explore` on its tree. -/
def exploredState (s : H) (budget made : Nat) :
    Option (List (ChoiceTree.Leaf ε α × Nat)) :=
  ((walker.meaning s).explore budget).map (List.map (shift made))

/-- What exhaustive mode gives for an entry of the work list: for the
values of a choice, the spec's `ChoiceTree.collect` of the states after
them. -/
def explored : Work H → Option (List (ChoiceTree.Leaf ε α × Nat))
  | .state s budget made => exploredState walker s budget made
  | .values _ k bs budget made =>
    ChoiceTree.collect (fun b => exploredState walker (k b) budget made) bs []

/-- A measure of an entry of the work list. -/
def Work.size : Work H → Nat
  | .state s _ _ => treeSize (walker.meaning s)
  | .values _ k bs _ _ => (bs.map fun b => treeSize (walker.meaning (k b)) + 1).sum + 1

/-- A measure of the work list that each step of `exploreFrom` lowers. -/
def workSize (ps : List (Work H)) : Nat :=
  (ps.map (Work.size walker)).sum

set_option wf.preprocess false in
/-- Exhaustive mode on a work list, after the leaves `acc`, the last first:
the spec's `ChoiceTree.collect` of `explored` over the work list. At a
choice it visits the values one at a time, from zero up, and so goes on
from a value only when it gets to it and stops at the first path over the
budget, as the spec does. -/
def exploreFrom : List (Work H) → List (ChoiceTree.Leaf ε α × Nat) → Option (List (ChoiceTree.Leaf ε α × Nat))
  | [], acc => some acc.reverse
  | .state s budget made :: rest, acc => match _h : walker.next s with
    | .leaf l => exploreFrom rest ((l, made) :: acc)
    | .choose w _ k =>
      if w ≤ budget then
        exploreFrom (.values w k (ChoiceTree.allBits w) (budget - w) (made + 1) :: rest) acc
      else none
  | .values _ _ [] _ _ :: rest, acc => exploreFrom rest acc
  | .values w k (b :: bs) budget made :: rest, acc =>
    exploreFrom (.state (k b) budget made :: .values w k bs budget made :: rest) acc
termination_by ps => workSize walker ps
decreasing_by
  · have := treeSize_pos (walker.meaning s)
    simp only [workSize, Work.size, List.map_cons, List.sum_cons]
    omega
  · have hs : treeSize (walker.meaning s) =
        ((ChoiceTree.allBits w).map fun b => treeSize (walker.meaning (k b)) + 1).sum + 2 := by
      rw [walker.tree_of_choose _h]; rfl
    simp only [workSize, Work.size, List.map_cons, List.sum_cons]
    omega
  · simp only [workSize, Work.size, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil]
    omega
  · simp only [workSize, Work.size, List.map_cons, List.sum_cons]
    omega

theorem shift_shift (made : Nat) : shift (ε := ε) (α := α) made ∘ shift 1 = shift (made + 1) := by
  funext p
  simp only [shift, Function.comp_apply, Prod.mk.injEq, true_and]
  omega

theorem explore_leafTree (l : ChoiceTree.Leaf ε α) (budget : Nat) :
    (leafTree l).explore budget = some [(l, 0)] := by
  cases l <;> rfl

theorem exploreFrom_eq (ps : List (Work H)) (acc : List (ChoiceTree.Leaf ε α × Nat)) :
    exploreFrom walker ps acc = ChoiceTree.collect (explored walker) ps acc := by
  fun_induction exploreFrom walker ps acc with
  | case1 acc => rfl
  | case2 s budget made rest acc l h ih =>
    rw [ih, ChoiceTree.collect]
    have he : explored walker (.state s budget made) = some [(l, made)] := by
      simp only [explored, exploredState]
      rw [walker.tree_of_leaf h, explore_leafTree]
      simp [shift]
    rw [he]
    rfl
  | case3 s budget made rest acc w c k h hw ih =>
    rw [ih]
    simp only [ChoiceTree.collect]
    have hE : ∀ φ : ChoiceTree.Leaf ε α × Nat → ChoiceTree.Leaf ε α × Nat,
        ChoiceTree.collect (fun b => ((walker.meaning (k b)).explore (budget - w)).map
          (List.map φ)) (ChoiceTree.allBits w) [] =
        (ChoiceTree.collect (fun b => (walker.meaning (k b)).explore (budget - w))
          (ChoiceTree.allBits w) []).map (List.map φ) :=
      fun φ => collect_map_list _ φ _ []
    have hv : explored walker (.values w k (ChoiceTree.allBits w) (budget - w) (made + 1)) =
        ChoiceTree.collect (fun b => ((walker.meaning (k b)).explore (budget - w)).map
          (List.map (shift (made + 1)))) (ChoiceTree.allBits w) [] :=
      rfl
    have hs : explored walker (.state s budget made) =
        (ChoiceTree.collect (fun b => ((walker.meaning (k b)).explore (budget - w)).map
          (List.map (shift 1))) (ChoiceTree.allBits w) []).map (List.map (shift made)) := by
      simp only [explored, exploredState]
      rw [walker.tree_of_choose h]
      simp only [ChoiceTree.explore, ite_eq_left hw]
      rfl
    rw [hv, hs, hE, hE]
    cases ChoiceTree.collect (fun b => (walker.meaning (k b)).explore (budget - w))
      (ChoiceTree.allBits w) [] with
    | none => rfl
    | some L => simp only [Option.map_some, List.map_map, shift_shift]
  | case4 s budget made rest acc w c k h hw =>
    rw [ChoiceTree.collect]
    have h2 : explored walker (.state s budget made) = none := by
      simp only [explored, exploredState]
      rw [walker.tree_of_choose h]
      simp only [ChoiceTree.explore, ite_eq_right hw, Option.map_none]
    rw [h2]
  | case5 w k budget made rest acc ih =>
    rw [ih, ChoiceTree.collect]
    rfl
  | case6 w k b bs budget made rest acc ih =>
    rw [ih]
    simp only [ChoiceTree.collect, explored]
    cases exploredState walker (k b) budget made with
    | none => rfl
    | some l =>
      simp only
      rw [collect_acc _ bs (l.reverseAux [])]
      cases ChoiceTree.collect (fun b => exploredState walker (k b) budget made) bs [] with
      | none => rfl
      | some L => simp [List.reverseAux_eq]

theorem map_shift_zero : ∀ l : List (ChoiceTree.Leaf ε α × Nat), l.map (shift 0) = l
  | [] => rfl
  | _ :: l => by rw [List.map_cons, map_shift_zero l]; rfl

/-- Sample an already suspended tree with the same tail loop used for a memory run. -/
def sampleTree {γ : Type} (t : ChoiceTree ε α) (draw : (w : Nat) → γ → BitVec w × γ) (g : γ) :=
  sampleFrom Walker.ofTree draw t g []

theorem sampleTree_eq {γ : Type} (t : ChoiceTree ε α) (draw : (w : Nat) → γ → BitVec w × γ) (g : γ) :
    sampleTree t draw g = t.sample draw g := by
  simp [sampleTree, sampleFrom_eq, Walker.ofTree]

/-- Explore an already suspended tree with the memory run's explicit work list. -/
def exploreTree (t : ChoiceTree ε α) (budget : Nat) :=
  exploreFrom Walker.ofTree [.state t budget 0] []

theorem exploreTree_eq (t : ChoiceTree ε α) (budget : Nat) : exploreTree t budget = t.explore budget := by
  rw [exploreTree, exploreFrom_eq, ChoiceTree.collect]
  simp only [explored, exploredState, Walker.ofTree, id_eq]
  cases t.explore budget <;> simp [ChoiceTree.collect, map_shift_zero]

end Machine

end KoanRef
