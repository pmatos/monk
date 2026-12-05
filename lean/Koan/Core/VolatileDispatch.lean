import Koan.Core.VolatileLaws
import Koan.Core.Observe
import Koan.Core.Semantics

/-! The two core operations whose access to memory uses a world. A volatile
store compares grants from its stored value; a private access location alone
never adds a handle. -/

namespace Koan.Core

open Memory

variable {N : Type} [DecidableEq N] (lay : N → MemLayout) (names : Nat → N)

/-- The executable world step selected by a core operation and its typed
operands, before running an ordinary operation's memory rule. -/
def Op.volatileStep? : (op : Op) → HVector toType (Koan.sig (d := CoreDialect) op) →
    Option (TraceState N (unitsOf lay) →
      VolatileStep (TraceState N (unitsOf lay)) (HVector toType (Koan.returnTypes (d := CoreDialect) op)))
  | .volatileLoad _ t a n, .cons p .nil => some (volatileLoadStep lay names n t a p)
  | .volatileStore _ t a n, .cons v (.cons p .nil) => some (volatileStoreStep lay names n ⟨t, v⟩ a p)
  | _, _ => none

/-- The selected operation exposes its actual access without an optional
fallback to the world-free rule. -/
def Op.volatileStep (op : Op) (h : op.isVolatile = true)
    (args : HVector toType (Koan.sig (d := CoreDialect) op)) :
    TraceState N (unitsOf lay) →
      VolatileStep (TraceState N (unitsOf lay)) (HVector toType (Koan.returnTypes (d := CoreDialect) op)) :=
  (op.volatileStep? lay names args).get (by
    cases op <;> try cases h
    case volatileLoad => cases args with | cons p rest => cases rest; rfl
    case volatileStore => cases args with | cons v rest => cases rest with | cons p rest => cases rest; rfl)

theorem Op.volatileStep?_eq (op : Op) (h : op.isVolatile = true)
    (args : HVector toType (Koan.sig (d := CoreDialect) op)) :
    op.volatileStep? lay names args = some (op.volatileStep lay names h args) := by
  simp [Op.volatileStep]

/-- Only the stored value grants pointers on a volatile store. -/
def storedPtrs : List (DVal CoreDialect) → List (Nat × Pointer)
  | ⟨t, v⟩ :: _ => t.ptrs v
  | [] => []

/-- A store's source and target must give the same ordered handles after
granting its value. Every other core operation imposes no extra agreement. -/
def Op.volatileAgree {w : N → Nat} (op : Op) : CallInputRel CoreDialect (TraceState N w) :=
  match op with
  | .volatileStore .. => fun xs s ys t =>
    (s.escapePtrs names (storedPtrs xs)).escaped = (t.escapePtrs names (storedPtrs ys)).escaped
  | _ => ExtAgree.always

theorem Op.volatileAgree_of_ordinary {w : N → Nat} (op : Op) (h : op.isVolatile = false) :
    op.volatileAgree (w := w) names = ExtAgree.always (d := CoreDialect) (σ := TraceState N w) := by
  cases op <;> first | rfl | cases h

end Koan.Core
