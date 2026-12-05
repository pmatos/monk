import Koan.Validation.Scope

/-!
# Addresses of callable symbols

Memory zero begins with its global allocations, then contains the definitions
in their table order, followed by the external declarations. An address always
selects a symbol in the enclosing table. Definitions keep their existing IDs.
-/

namespace Koan

/-- The order of function allocations in this table. Definitions precede declarations,
as in call resolution. -/
def SymbolTable.callableNames (t : SymbolTable d) : List Name :=
  t.funcs.map (·.name) ++ t.externs.map (·.name)

/-- The first allocated address of this callable name. -/
def callableId? (base : Nat) (names : List Name) (name : Name) : Option Nat :=
  let i := names.idxOf name
  if i < names.length then some (base + i) else none

/-- The callable at an allocation of memory zero. -/
def callableAt? (base : Nat) (names : List Name) (id : Nat) : Option Name :=
  if id < base then none else names[id - base]?

/-- A valid address selects its original symbol, even in an unvalidated table
with repeated declarations. -/
theorem callableAt_of_id {base id : Nat} {names : List Name} {name : Name}
    (h : callableId? base names name = some id) : callableAt? base names id = some name := by
  unfold callableId? at h
  dsimp only at h
  split at h
  next hi =>
    cases h
    simp [callableAt?, List.getElem?_eq_getElem hi, List.getElem_idxOf]
  next => cases h

/-- Exactly the accepting function references have a callable address. -/
theorem SymbolTable.callableId_found (t : SymbolTable d) (base : Nat) (name : Name) :
    (callableId? base t.callableNames name).isSome =
      (FuncRef.mk name true).found t.symbols t.declarations := by
  have membership : (callableId? base t.callableNames name).isSome =
      decide (name ∈ t.callableNames) := by
    unfold callableId?
    dsimp only
    split <;> rename_i h <;> simp_all only [List.idxOf_lt_length_iff, Option.isSome_some,
      Option.isSome_none, decide_true, decide_false]
  rw [membership]
  apply Bool.eq_iff_iff.mpr
  simp [SymbolTable.callableNames, FuncRef.found, SymbolTable.symbols, SymbolTable.declarations,
    List.isSome_find?]
  grind

end Koan
