import Koan.Core.Signature
import Koan.Core.AllocaText

/-!
An indirect call spells its signature using the existing attribute grammar:
`%r: i32 = call_indirect params(i8) results(i32) %callee, %a @0`. An
indirect tail call binds nothing, so it spells only its parameters:
`tail_call_indirect params(i8) %callee, %a @0`.
The first operand must be a pointer in memory zero. The remaining operands
and the definitions must match the stated parameter and result types.
-/

namespace Koan.Core

/-- The parameter and result types written at a call through a pointer. -/
def indirectCallAttrs (ts rs : List Ty) : List Attr :=
  [.app "params" (ts.map Ty.attr), .app "results" (rs.map Ty.attr)]

/-- The parameter types written at a tail call through a pointer. It binds
no result, so it writes none. -/
def tailCallAttrs (ts : List Ty) : List Attr :=
  [.app "params" (ts.map Ty.attr)]

/-- Compare the written types to the types at this site, using the same
decoder as a typed stack allocation. Validation checks their widths. -/
def matchesCallTypes : List Attr → List Ty → Bool
  | [], [] => true
  | a :: as, t :: ts => Ty.decodeAny a == some t && matchesCallTypes as ts
  | _, _ => false

/-- Check the declared signature against the SSA operands and definitions. -/
def decodeIndirectCall (as : List Attr) (ts rs : List Ty) : Option Op :=
  match as, ts with
  | [.app "params" ps, .app "results" qs], .ptr 0 :: args =>
    if matchesCallTypes ps args && matchesCallTypes qs rs then some (.callIndirect args rs) else none
  | _, _ => none

/-- Check a tail call's declared parameter types against its operands. It
binds nothing. -/
def decodeTailCallIndirect (as : List Attr) (ts rs : List Ty) : Option Op :=
  match as, ts, rs with
  | [.app "params" ps], .ptr 0 :: args, [] =>
    if matchesCallTypes ps args then some (.tailCallIndirect args) else none
  | _, _, _ => none

end Koan.Core
