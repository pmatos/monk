import Koan.Core.ExtCallRule
import Koan.Core.AsmRequest

/-!
# Addresses in an unobservable answer

The program can evaluate the same assembly key before and after the world
receives another external handle. A keyed answer names an existing allocation
by memory and identity, or an allocation made by this answer by its position
among its allocation actions. Converting these references at the actual call
preserves the answer across changes to the external handle list.
-/

namespace Koan.Core

open Memory

inductive AsmRef where
  | existing (memory : Nat) (alloc : AllocId)
  | fresh (index : Nat)
  deriving Repr, DecidableEq

/-- Only pointers in a keyed result need assembly references. Integers and
floats carry exactly the same bits and poison as other core results. -/
def Ty.asmValue : Ty → Type
  | .ptr _ => PoisonOr (Option AsmRef × Int)
  | .int w => PoisonOr (BitVec w)
  | .float e m => PoisonOr (BitVec (floatWidth e m))

abbrev AsmValue := (t : Ty) × t.asmValue

inductive AsmUnit where
  | bits (value : Nat)
  | poison
  | frag (memory : Nat) (ref : Option AsmRef) (offset : Int) (index : Nat)
  deriving Repr, DecidableEq

inductive AsmAction where
  | store (dest : AsmRef) (offset : Nat) (units : List AsmUnit)
  | alloc (memory count alignLog : Nat)
  | free (dest : AsmRef)
  deriving Repr, DecidableEq

/-- One complete result of consulting the keyed world. The same list of
allocation actions can create different fresh objects each time it runs. -/
structure AsmAnswer where
  values : List AsmValue
  actions : List AsmAction

variable {N : Type} [DecidableEq N] {w : N → Nat} (μ : Nat → N)

/-- Resolve a reference into the current view, after the actions so far.
Existing IDs refer to the entry view. A fresh index becomes available after
its allocation action. -/
def AsmRef.handle (start : Nat) (s : TraceState N w) : AsmRef → Option Nat
  | .existing n a => (s.escaped.idxOf? (μ n, a)).filter (· < start)
  | .fresh i => if start + i < s.escaped.length then some (start + i) else none

def AsmRef.ptrHandle (start : Nat) (s : TraceState N w) (ref : Option AsmRef) :
    Option (Option Nat) :=
  match ref with
  | none => some none
  | some r => some <$> r.handle μ start s

def AsmUnit.resolve (start : Nat) (s : TraceState N w) : AsmUnit → Option WUnit
  | .bits b => some (.bits b)
  | .poison => some .poison
  | .frag n p o i => return .frag n (← AsmRef.ptrHandle μ start s p) o i

def AsmAction.resolve (start : Nat) (s : TraceState N w) : AsmAction → Option WorldAct
  | .store to o us => return .store (← to.handle μ start s) o (← us.mapM (AsmUnit.resolve μ start s))
  | .alloc n k al => some (.alloc n k al)
  | .free r => .free <$> r.handle μ start s

def AsmValue.resolve (start : Nat) (s : TraceState N w) : AsmValue → Option (DVal CoreDialect)
  | ⟨.int w, v⟩ => some ⟨.int w, v⟩
  | ⟨.float e m, v⟩ => some ⟨.float e m, v⟩
  | ⟨.ptr n, .poison⟩ => some ⟨.ptr n, .poison⟩
  | ⟨.ptr n, .value (p, o)⟩ => do
    let h ← AsmRef.ptrHandle μ start s p
    return ⟨.ptr n, .value ⟨h, o⟩⟩

end Koan.Core
