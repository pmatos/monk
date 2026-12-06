import KoanRef.AsmKeyInput

/-! Key rows are independent of ordered responses and keep allocation IDs
stable in operands, reads, pointer results and stored pointer fragments. -/

namespace KoanTest.AsmKeyInput

open Koan Koan.Core Koan.Memory KoanRef.AsmKeyInput

private def block := "key asm(\"host\", \"uses spaces\", \"=r,r\", clobbers(\"cc\"), effects(reads(0), writes(0), allocates(0))) "
private def args := "results(ptr, f32) args(val(ptr, ptr(3, -11)), val(i1, true)) "
private def readA := "read(0, 3, frag(0, 7, -11, 0), poison)"
private def readB := "read(0, 7, bits(9))"
private def result := " returned(values(ptr(fresh(0), -3), 1.0), actions(alloc(0, 1, 0), store(existing(0, 3), 0, frag(0, fresh(0), -3, 0)), free(existing(0, 7))))"
private def row (a b : String) := block ++ args ++ "reads(" ++ a ++ ", " ++ b ++ ")" ++ result

#guard (do
  let (k, r) ← (read (row readA readB)).toOption
  let [.mk (.ptr 0) (.value p), .mk (.int 1) (.value bit)] := k.args | none
  let .returned a := r | none
  let [.mk (.ptr 0) (.value (ref, o)), .mk (.float 8 23) (.value fl)] := a.values | none
  pure (p == ⟨some 3, -11⟩ && bit == 1 && ref == some (.fresh 0) && o == -3 &&
    fl.toNat == 0x3f800000 && k.reads == [⟨0, 3, [.frag 0 (some 7) (-11) 0, .poison]⟩, ⟨0, 7, [.bits 9]⟩] &&
    a.actions == [.alloc 0 1 0, .store (.existing 0 3) 0 [.frag 0 (some (.fresh 0)) (-3) 0], .free (.existing 0 7)])) == some true

private def errorOf {α : Type} : Except String α → Option String
  | .error e => some e
  | .ok _ => none

#guard errorOf (read (row readA readA)) == some "repeated assembly read allocation"
#guard errorOf (split ("answer 8\n" ++ row readA readB ++ "\n" ++ row readB readA)) ==
  some "line 3: repeated assembly key"
#guard (read ((row readA readB) ++ " %trailing")).toOption.isNone
#guard (read ((row readA readB) ++ " $")).toOption.isNone
#guard (read ((row readA readB).replace "values(ptr(fresh(0), -3), 1.0)" "values(ptr(fresh(0), -3))")).toOption.isNone
#guard (read ((row readA readB).replace "val(i1, true)" "val(i1, 1)")).toOption.isNone
#guard (read ((row readA readB).replace "ptr(3, -11)" "ptr(fresh(0), -11)")).toOption.isNone
#guard (read ((row readA readB).replace ", writes(0)" ", observable")).toOption.isNone

private def ubRow (effect : String) :=
  "key asm(\"h\", \"t\", \"\", clobbers(), effects(" ++ effect ++ ")) results() args() reads() ub(\"denied\")"

#guard (read (ubRow "may_ub")).toOption.isSome
#guard (read (ubRow "")).toOption.isNone
#guard ((split ("# heading\r\n\t" ++ ubRow "may_ub" ++ "\r\nanswer 8")).toOption.map Prod.snd) ==
  some "# heading\r\n\nanswer 8"

end KoanTest.AsmKeyInput
