import KoanTest.Bit
import Koan.Sum.Lift

/-!
A lift carries the larger dialect's place effects (#53, stage 3d-1). The
lift of `bit` into a dialect `big` names a place of `big`'s types as an
effect of `big`'s, in the lift's memories, and not as the empty set. This
dialect `big` declares may-UB at every place, so the test sees the effect
survive the lift.
-/

namespace KoanTest

open Koan

/-! # A dialect with a place effect -/

/-- The big dialect's own type. -/
inductive BigTy where
  | bump
  deriving Repr, DecidableEq

/-- The big dialect's own op: none runs here. -/
inductive BigOp where
  | nop
  deriving Repr, DecidableEq

/-- A big type denotes `Unit`. -/
instance : TyDenote BigTy := ⟨fun _ => Unit⟩

/-- The dialect, over the core's types. -/
abbrev BigDialect : Dialect := CoreDialect.over ⟨BigOp, BigTy⟩

/-- The big dialect hangs a may-UB at every place of a signature, and names
one memory. -/
instance : DialectEffects BigDialect where
  Mem := Unit
  poisonClass := fun _ => .propagates
  effects := fun _ => {}
  numbered := fun _ => none
  placeEffects := fun _ _ => { mayUB := true }

/-- The core's memories, as the big dialect's one memory. -/
def coreMemInBig : DialectEffects.Mem CoreDialect → DialectEffects.Mem BigDialect := fun _ => ()

/-- `bit` lifted into the big dialect. -/
abbrev BitOverBig : Dialect :=
  BitExt.lift CoreDialect (TyIncl.inl (B := BigTy)) coreMemInBig

/-- The lift's effects, as the lift over the big dialect states them. -/
instance : DialectEffects (BigDialect.over BitOverBig) :=
  Dialect.lift.instDialectEffects (e := BitExt) (dep := CoreDialect) (big := BigDialect)
    (ι := TyIncl.inl (B := BigTy)) (μ := coreMemInBig)

/-! # The lift carries the effect -/

/-- At a place of the big dialect's types, the lift declares the big
dialect's effects, in the lift's memories. -/
theorem placeEffects_big (as : List Attr) (t : CoreDialect.Ty) :
    placeEffects (d := BigDialect.over BitOverBig) as (.inl (.inl t)) =
      (placeEffects (d := BigDialect) as (.inl t)).map
        (Sum.inl : DialectEffects.Mem BigDialect → DialectEffects.Mem BigDialect ⊕ Empty) :=
  rfl

/-- The lift's effects at a big place are not empty: they keep the big
dialect's may-UB. -/
example : (placeEffects (d := BigDialect.over BitOverBig) ([] : List Attr)
    (.inl (.inl (Core.Ty.int 8)))).mayUB = true :=
  rfl

end KoanTest
