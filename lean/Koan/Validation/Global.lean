import Koan.Validation.Layout

/-!
A global names a block of units of one memory, with its initial units
(ADR-2026-11-09-1546). It is valid in a module whose data layout is `l`,
as an item of a symbol table whose globals are `gs`, when its numbers are at most
`2^64 - 1`, so that the text can write it, the module has its memory, its
alignment is valid as an entry's is, each piece of its initializer fits,
and the initializer takes no more units than the global's size.

A piece of `units(…)` fits when each of its units is below `2^U`, where
`U` is the unit width of the global's memory. A piece `addr(@s, K)` fits
when `@s` names a global, a defined function or an external declaration
of the global's own symbol table (ADR-2026-11-10-1510; the human's ruling
of 2026-12-05 on #182 for declarations). It takes the units of one pointer
of the target's memory in the global's memory, as a pointer stored there
does (ADR-2026-11-12-2125). The allocation of a function or a declaration
is in memory 0 (#48).
The units past the initializer are the run's question,
not validation's.
-/

namespace Koan

/-- The global of the symbol `s` among the globals `gs` of a table: the
first with that symbol. -/
def Global.named? (gs : List Global) (s : Name) : Option Global :=
  gs.find? (·.name == s)

/-- The memory of an initializer's target in its own table, whose
globals, definitions and external declarations are `gs`, `fs` and `es`: a
global's memory, or memory 0 for a defined function or a declaration. -/
def Global.targetMem? {d : Dialect} (gs : List Global) (fs : List (Func d)) (es : List (Extern d))
    (s : Name) : Option Nat :=
  ((Global.named? gs s).map (·.mem)) <|>
    (if fs.any (·.name == s) || es.any (·.name == s) then some 0 else none)

/-- The units that a piece of an initializer takes in the memory `n` of a
module whose data layout is `l`, with target memories given
by `memOf`: one for each unit it gives, its count of zeros, or the units of one
pointer of the memory of its target, and none when the symbol has no address. -/
def InitPiece.unitCount (l : DataLayout) (memOf : Name → Option Nat) (n : Nat) : InitPiece → Nat
  | .units us => us.length
  | .zeros k => k
  | .addr s _ =>
    match memOf s with
    | some m => (l.entry n).bitsUnits (l.entry m).pointer
    | none => 0

/-- The units that a global's initializer takes, with target memories given by
`memOf`, in a module whose data layout is `l`. -/
def Global.initUnits (l : DataLayout) (memOf : Name → Option Nat) (g : Global) : Nat :=
  g.init.foldl (fun n p => n + p.unitCount l memOf g.mem) 0

/-- A piece of an initializer fits in the memory `n` of a module whose data
layout is `l`, with target memories given by `memOf`: each unit it
gives is below `2^U`, for the memory's unit width `U`, and each address
names a symbol that `memOf` resolves. -/
def InitPiece.Fits (l : DataLayout) (memOf : Name → Option Nat) (n : Nat) : InitPiece → Prop
  | .units us => ∀ u ∈ us, u < 2 ^ (l.entry n).unit
  | .zeros _ => True
  | .addr s _ => (memOf s).isSome

/-- A global is valid with target memories given by `memOf`, in a
module whose data layout is `l`: its numbers are within the limit, the module has its memory,
its alignment is valid, each piece of its initializer fits, and the
initializer takes no more than its size. -/
structure Global.Valid (l : DataLayout) (memOf : Name → Option Nat) (g : Global) : Prop where
  limits : g.InLimits
  memory : l.Declares g.mem
  align : MemLayout.ValidAlign g.align
  pieces : ∀ p ∈ g.init, p.Fits l memOf g.mem
  size : g.initUnits l memOf ≤ g.size

variable {d : Dialect}

/-- Each global of each symbol table of a module is valid in the module's
data layout, as an item of its own table. -/
def Module.GlobalsValid (m : Module d) : Prop :=
  ∀ t ∈ m.tables, ∀ g ∈ t.globals, g.Valid m.layout (Global.targetMem? t.globals t.funcs t.externs)

end Koan
