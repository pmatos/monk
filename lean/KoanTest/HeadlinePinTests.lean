import KoanTest.HeadlinePin

/-!
Tests of `#pin_headline` (docs/proof-trust.md): the pin ignores the names of
bound variables and the proof, and the command names a missing declaration
and a changed statement.
-/

namespace KoanTest.PinTest

theorem byName (x : Nat) : x + 0 = x := rfl

theorem otherName (y : Nat) : y + 0 = y := Nat.add_zero y

theorem weaker (x : Nat) (_ : 0 < x) : x + 0 = x := rfl

end KoanTest.PinTest

-- Two theorems that differ only in a binder's name and in their proofs share a pin.
#pin_headline
  KoanTest.PinTest.byName "720014397"
  KoanTest.PinTest.otherName "720014397"

-- A statement with an added hypothesis has another pin, and a missing name fails.
/-- error: #pin_headline found 2 problems:
the statement of KoanTest.PinTest.weaker changed: its pin is now "370176318". Only the human re-pins it.
KoanTest.PinTest.gone is not declared -/
#guard_msgs in
#pin_headline
  KoanTest.PinTest.weaker "720014397"
  KoanTest.PinTest.gone "720014397"
