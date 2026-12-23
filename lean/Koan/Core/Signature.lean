import Koan.Core.Ops
import Koan.Syntax.Module

/-!
The core dialect is koan's first dialect. Its signature gives the operand and
result types of every core op, and says which ops end a block and how many
successors they have.

An indirect call takes a memory-zero pointer before its declared parameters.
The values it binds have the result types written at the call site. A tail
call, direct or indirect, ends its block, has no successor and binds no
value: its callee returns to its caller's caller (#54).

This section gives, in order: the core dialect, the types of each op's
operands and results, among them those that `asm`, the calls and the tail
calls carry in their instances, the terminators and their successors with the
signature that these make up, the extension that a signature place's
`sext` or `zext` marker asks for, and a shorthand that the examples use to
write an op.
-/

namespace Koan

/-- The core dialect: the M0 op instances and the M0 types. -/
abbrev CoreDialect : Dialect := ⟨Core.Op, Core.Ty⟩

namespace Core

/-- `iN` with `N = w`. -/
abbrev i (w : Nat) : Ty := .int w

/-- The operand types of each core op. -/
def Op.sig : Op → List Ty
  | .const _ _ | .fconst .. | .poison _ | .br | .unreachable | .alloca .. | .globalAddr ..
  | .funcAddr .. => []
  | .add w _ | .sub w _ | .mul w _ | .sdiv w _ | .udiv w _ | .srem w | .urem w
  | .and w | .or w | .xor w | .shl w | .lshr w | .ashr w | .icmp _ w => [i w, i w]
  | .fcmp _ _ e m | .fbin _ _ e m => [.float e m, .float e m]
  | .funary _ _ e m => [.float e m]
  | .fma _ _ e m => [.float e m, .float e m, .float e m]
  | .select w => [i 1, i w, i w]
  | .zext m _ | .sext m _ | .trunc m _ => [i m]
  | .toBits e m => [.float e m]
  | .ofBits e m => [i (floatWidth e m)]
  | .sitofp _ n .. | .uitofp _ n .. => [i n]
  | .fpext e m .. | .fptrunc _ e m .. | .fptosi e m _ | .fptoui e m _ => [.float e m]
  | .ptradd n w | .fieldAddr _ _ n (some w) => [.ptr n, i w]
  | .fieldAddr _ _ n none => [.ptr n]
  | .load _ _ _ n | .loadPtr _ _ _ n | .loadFloat _ _ _ _ n => [.ptr n]
  | .volatileLoad _ _ _ n => [.ptr n]
  | .volatileStore _ t _ n => [t, .ptr n]
  | .store _ w _ n => [i w, .ptr n]
  | .storePtr _ m _ n => [.ptr m, .ptr n]
  | .storeFloat _ e m _ n => [.float e m, .ptr n]
  | .memCopy _ _ w n => [.ptr n, .ptr n, i w]
  | .memSet _ v w n => [.ptr n, i v, i w]
  | .ptrExpose n _ => [.ptr n]
  | .ptrFromInt _ w => [i w]
  | .freeze w => [i w]
  | .condBr => [i 1]
  | .ret ts => ts
  | .asmBlock _ ts _ | .call _ ts _ _ | .tailCall _ ts => ts
  | .callIndirect ts _ | .tailCallIndirect ts => .ptr 0 :: ts

/-- The result types of each core op. -/
def Op.returnTypes : Op → List Ty
  | .const w _ | .add w _ | .sub w _ | .mul w _ | .sdiv w _ | .udiv w _
  | .srem w | .urem w | .and w | .or w | .xor w | .shl w | .lshr w | .ashr w
  | .select w | .freeze w | .poison w => [i w]
  | .fconst e m _ | .fbin _ _ e m | .funary _ _ e m | .fma _ _ e m => [.float e m]
  | .icmp _ _ | .fcmp .. => [i 1]
  | .zext _ n | .sext _ n | .trunc _ n => [i n]
  | .toBits e m => [i (floatWidth e m)]
  | .ofBits e m => [.float e m]
  | .sitofp _ _ e m | .uitofp _ _ e m => [.float e m]
  | .fpext _ _ e' m' | .fptrunc _ _ _ e' m' => [.float e' m']
  | .ptradd n _ | .fieldAddr _ _ n _ | .globalAddr _ n | .funcAddr _ n | .alloca _ _ _ _ n
  | .ptrFromInt n _ =>
    [.ptr n]
  | .ptrExpose _ w => [i w]
  | .fptosi _ _ n | .fptoui _ _ n => [i n]
  | .volatileLoad _ t _ _ => [t]
  | .volatileStore .. => []
  | .load _ w _ _ => [i w]
  | .loadPtr _ m _ _ => [.ptr m]
  | .loadFloat _ e m _ _ => [.float e m]
  | .br | .condBr | .ret _ | .unreachable | .store .. | .storePtr .. | .storeFloat ..
  | .memCopy .. | .memSet .. | .tailCall .. | .tailCallIndirect _ => []
  | .asmBlock _ _ rs | .call _ _ rs _ | .callIndirect _ rs => rs

/-- `br`, `cond_br`, `ret`, `unreachable` and the two tail calls end a
block. -/
def Op.isTerminator : Op → Bool
  | .br | .condBr | .ret _ | .unreachable | .tailCall .. | .tailCallIndirect _ => true
  | _ => false

/-- `br` has one successor and `cond_br` two; no other op has any. -/
def Op.succCount : Op → Nat
  | .br => 1
  | .condBr => 2
  | _ => 0

/-- The extension that a list of signature attributes asks for: `some true`
for `sext`, `some false` for `zext`, and none. -/
def marker? : List Attr → Option Bool
  | [.word w] => if w == "sext" then some true else if w == "zext" then some false else none
  | _ => none

/-- A core op with no regions: its results, op instance, operands, location
reference and successors. The examples and checks of this spec build their
ops with it. -/
def op (results : List (Name × Ty)) (o : Op) (operands : List Name) (loc : LocRef := 0)
    (succs : List Succ := []) : Operation CoreDialect :=
  { results, op := o, operands, succs, regions := [], loc }

end Core

instance : DialectSignature CoreDialect where
  sig := Core.Op.sig
  returnTypes := Core.Op.returnTypes
  isTerminator := Core.Op.isTerminator
  succCount := Core.Op.succCount

end Koan
