import KoanTest.CoreExtCallRule

/-!
The ordinary-operation clause of the trace guard. Use a typed pointer-store
instruction and give it the agreement required of a volatile pointer store.
A call-style agreement over all the operands would accept the counterexample
because the address and the target's stored pointer name the same allocation.
-/

namespace KoanTest.TraceOperandGuard

open Koan Koan.Core Koan.Memory KoanTest.CoreExtCallRule

private abbrev A := DialectTrace.Acts CoreDialect
private abbrev S := TraceState Nat w
private abbrev lay : Nat → MemLayout := fun _ => MemLayout.default
local instance : DialectRun CoreDialect (TraceM (Step A) S) :=
  DialectTrace.stepAt (d := CoreDialect) lay id RunItems.empty

private def p : Pointer := ⟨some 0, 0⟩
private def s : S := st [blk (List.replicate 8 .poison)] []
private def write := op [] (.storePtr .nonatomic 0 (some 1) 0) ["value", "location"]
private def ret := op [] (.ret []) []
private def f : Func CoreDialect :=
  { name := "f", params := [("value", .ptr 0), ("location", .ptr 0)], results := [],
    body := { blocks := [{ label := "entry", params := [], body := [write, ret] }] } }
private def M : Module CoreDialect := { items := [.func f], locs := [] }

private def operands (v : PoisonOr Pointer) : HVector toType (sig write.op) := .cons v (.cons (.value p) .nil)
private def cfg (v : PoisonOr Pointer) : TCfg CoreDialect Nat w :=
  ⟨f, ["value", "location"].zip (operands v).toDVals, [write, ret], s⟩

private def agree : TraceAgree CoreDialect S where
  external := ExtAgree.escaped id
  operation op := if op = write.op then fun vs x vs' y =>
    (x.escapePtrs id (HasPtrs.ptrs (vs.take 1))).escaped =
    (y.escapePtrs id (HasPtrs.ptrs (vs'.take 1))).escaped else ExtAgree.always

/-- An external call would hand out the destination on both paths. -/
example : agree.external (operands .poison).toDVals s (operands (.value p)).toDVals s := by
  exact congrArg (fun x : S => (x.reach id 0).escaped)
    (show s.escapePtrs id [(0, p)] = s.escapePtrs id [(0, p), (0, p)] from rfl)

/-- An ordinary operation running its own guarded rule sees the stored
value and the destination separately. The poison source grants no handle,
so this pair cannot belong to any guard that requires equal store escapes. -/
example {G : TCfg CoreDialect Nat w → _ → Prop} (guard : TCfg.Guard A agree M M G) :
    ¬ G (cfg .poison) (cfg (.value p)) := by
  intro inside
  have mismatch := guard.operation (o := write) (args := operands .poison) (args' := operands (.value p))
    inside rfl rfl rfl rfl rfl rfl rfl
  change ([] : List (Nat × AllocId)) = [(0, 0)] at mismatch
  cases mismatch

/-- Identical inputs admit this guard even with an operation-specific
escape condition. -/
example : TCfg.Guard A agree M M Eq := by
  refine TCfg.Guard.eq (A := A) (by
    letI : HooksDefault CoreDialect (TraceM (Step A) S) :=
      TraceHooksDefault.stepAt (d := CoreDialect) lay id RunItems.empty
    exact EntersOnce.of_default) (agree := agree) (fun _ _ => rfl) Ty.isRefinedBy_refl
    (Act.isRefinedBy_refl Event.isRefinedBy_refl) ?_
  intro op vs s'
  by_cases h : op = write.op <;> simp [agree, h, ExtAgree.always]

end KoanTest.TraceOperandGuard
