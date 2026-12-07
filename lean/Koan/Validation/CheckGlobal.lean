import Koan.Validation.CheckLayout
import Koan.Validation.Global

/-!
The check of a global names each rule of a valid global that it breaks
(ADR-2026-11-09-1546): a number above the limit, a memory that the data
layout does not declare, an alignment that is not valid, the first unit of
each `units(…)` piece that does not fit its memory's unit, each address of
a symbol outside the globals, defined functions and external declarations
of its table, and an initializer that takes more units than the global's
size. Whether a unit fits is checked by a
shift, so a memory of wide units costs no power of two.
-/

namespace Koan

instance InitPiece.decidableInLimits (p : InitPiece) : Decidable p.InLimits := by
  cases p <;> unfold InitPiece.InLimits <;> infer_instance

/-- Whether a global's numbers are within the limit is decided piece by
piece with `List.all`, which takes no stack per piece. -/
instance Global.decidableInLimits (g : Global) : Decidable g.InLimits :=
  decidable_of_iff (g.mem ≤ Aggregate.limit ∧ g.size ≤ Aggregate.limit ∧
      g.align ≤ Aggregate.limit ∧ g.init.all fun p => decide p.InLimits)
    (by simp [Global.InLimits, List.all_eq_true])

/-- A unit is below `2^w` exactly when shifting it right by `w` leaves 0. -/
theorem lt_two_pow_iff_shiftRight (u w : Nat) : u < 2 ^ w ↔ u >>> w = 0 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff]
  simp

/-- A problem about the global `g`. -/
def Global.problem (g : Global) (message : String) : Problem := { message, func := g.name }

/-- The problems of a piece of the initializer of the global `g`, an item
of a table with target memories `memOf`, in a module whose data layout is `l`:
the first unit that does not fit, or an address of a symbol that names no
global, defined function or external declaration of the table. -/
def InitPiece.problems (l : DataLayout) (memOf : Name → Option Nat) (g : Global) : InitPiece → List Problem
  | .units us =>
    match us.find? (fun u => u >>> (l.entry g.mem).unit != 0) with
    | some u => [g.problem ("the unit " ++ toString u ++ " of the initializer does not fit in " ++
        toString (l.entry g.mem).unit ++ " bits")]
    | none => []
  | .zeros _ => []
  | .addr s _ => need ((memOf s).isSome) (g.problem ("the initializer's address of @" ++
      s ++ " names no global, defined function or external declaration of its table"))

theorem InitPiece.problems_eq_nil (l : DataLayout) (memOf : Name → Option Nat) (g : Global) (p : InitPiece) :
    p.problems l memOf g = [] ↔ p.Fits l memOf g.mem := by
  cases p with
  | units us =>
    simp only [InitPiece.problems, InitPiece.Fits, lt_two_pow_iff_shiftRight]
    cases hf : us.find? (fun u => u >>> (l.entry g.mem).unit != 0) with
    | some u =>
      have hm := List.mem_of_find?_eq_some hf
      have hp := List.find?_some hf
      simp only [reduceCtorEq, false_iff, Classical.not_forall]
      exact ⟨u, hm, by simpa using hp⟩
    | none =>
      simp only [true_iff]
      intro u hu
      simpa using List.find?_eq_none.mp hf u hu
  | zeros => simp [InitPiece.problems, InitPiece.Fits]
  | addr s k => simp [InitPiece.problems, InitPiece.Fits, need_eq_nil]

instance InitPiece.decidableFits (l : DataLayout) (memOf : Name → Option Nat) (g : Global) (p : InitPiece) :
    Decidable (p.Fits l memOf g.mem) :=
  decidable_of_iff _ (p.problems_eq_nil l memOf g)

/-- The problems of a global, an item of a table with target memories `memOf`, in
a module whose data layout is `l`: each rule of a valid global that it
breaks. -/
def Global.problems (l : DataLayout) (memOf : Name → Option Nat) (g : Global) : List Problem :=
  need g.InLimits (g.problem "a number of the global is above 2^64 - 1") ++
  need (l.Declares g.mem) (g.problem ("the global lives in memory " ++ toString g.mem ++
    ", which the data layout does not declare")) ++
  need (MemLayout.ValidAlign g.align) (g.problem ("the global is aligned to " ++
    toString g.align ++ " units: an alignment is a power of two no larger than 16777215")) ++
  g.init.flatMap (InitPiece.problems l memOf g) ++
  need (g.initUnits l memOf ≤ g.size) (g.problem ("the initializer takes " ++
    toString (g.initUnits l memOf) ++ " units, more than the global's size, " ++ toString g.size))

/-- The check of a global decides `Global.Valid`. -/
theorem Global.problems_eq_nil (l : DataLayout) (memOf : Name → Option Nat) (g : Global) :
    g.problems l memOf = [] ↔ g.Valid l memOf := by
  simp only [Global.problems, List.append_eq_nil_iff, need_eq_nil, List.flatMap_eq_nil_iff,
    InitPiece.problems_eq_nil]
  exact ⟨fun ⟨⟨⟨⟨a, b⟩, c⟩, e⟩, f⟩ => ⟨a, b, c, e, f⟩, fun ⟨a, b, c, e, f⟩ => ⟨⟨⟨⟨a, b⟩, c⟩, e⟩, f⟩⟩

instance Global.decidableValid (l : DataLayout) (memOf : Name → Option Nat) (g : Global) :
    Decidable (g.Valid l memOf) :=
  decidable_of_iff _ (g.problems_eq_nil l memOf)

/-- The problems of the globals of a symbol table, each in its own table. -/
def SymbolTable.globalProblems {d : Dialect} (l : DataLayout) (t : SymbolTable d) : List Problem :=
  let gs := t.globals
  gs.flatMap (Global.problems l (Global.targetMem? gs t.funcs t.externs))

theorem SymbolTable.globalProblems_eq_nil {d : Dialect} (l : DataLayout) (t : SymbolTable d) :
    t.globalProblems l = [] ↔
      ∀ g ∈ t.globals, g.Valid l (Global.targetMem? t.globals t.funcs t.externs) := by
  simp [SymbolTable.globalProblems, List.flatMap_eq_nil_iff, Global.problems_eq_nil]

end Koan
