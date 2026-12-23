import Koan.Core.Signature

/-!
A direct call names its callee and, at a call to a variadic declaration,
the extra operands that pass an aggregate by value:
`%n: i32 = call @printf byval(1, @pair) %fmt, %s @0` (#53, stage 7b). An
extra operand has no parameter to carry `byval(@L)`, so the call carries
it as `byval(i, @L)`, where `i` counts the call's operands from zero. The
markers follow the callee's symbol, in the order the call holds them.
-/

namespace Koan.Core

/-- The call attribute `byval(i, @L)` that marks operand `i` with the
layout `@L`. -/
def byvalSiteAttr (m : Nat × String) : Attr :=
  .app "byval" [.int m.1, .sym m.2]

/-- Read the markers that follow a call's callee: each one `byval(i, @L)`
with `i` not negative. -/
def decodeByvalSites : List Attr → Option (List (Nat × String))
  | [] => some []
  | a :: as => match a with
    | .app "byval" [.int i, .sym l] =>
      if 0 ≤ i then (decodeByvalSites as).map ((i.toNat, l) :: ·) else none
    | _ => none

/-- Read a direct call: its callee's symbol, then its markers. -/
def decodeCall (as : List Attr) (ts rs : List Ty) : Option Op :=
  match as with
  | .sym f :: rest => (decodeByvalSites rest).map (.call f ts rs)
  | _ => none

end Koan.Core
