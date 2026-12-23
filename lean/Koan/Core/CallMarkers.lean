import Koan.Core.OpEffects
import Koan.Syntax.Module

/-!
# The markers of a call's aggregates

The core marks a place of a signature of type `ptr<N>` with `byval(@L)`, on
a parameter, or `sret(@L)`, on a result (#53, ADR-2026-11-09-1550). Each
names a layout `@L` of the module; the section on the copies of a call's
aggregates gives them their meaning. This section reads the layout a
marker names, and declares what the copies at a marked place may do: read,
write, allocate and free in the memory `N` of the place's pointer, and end
in UB, through a poison pointer or a layout that the run does not know.
They give no poison: the argument a callee receives and the result a call
gives are pointers to the copies, which are never poison. A place with no
marker, or a marker on another type, declares no effect, as it does
nothing. A direct call's own markers `byval(i, @L)` give its extra operand
`i` the parameter's marker `byval(@L)` (`siteMarks`, stage 7b).
-/

namespace Koan.Core

/-- The layout that a marker's arguments name: `some L` for `[@L]`, and
`none` otherwise. Each case names its constructors, so that the definition
needs no axiom. -/
def layoutArg? : List Attr → Option Name
  | [] => none
  | a :: [] => match a with
    | .sym l => some l
    | .word _ | .int _ | .str _ | .app _ _ | .float _ => none
  | _ :: _ :: _ => none

/-- The layout that the marker `w` of a place names: `some L` for the
place's attributes `[w(@L)]`, and `none` otherwise. -/
def markedLayout? (w : String) : List Attr → Option Name
  | [] => none
  | a :: [] => match a with
    | .app h args => if h = w then layoutArg? args else none
    | .word _ | .int _ | .str _ | .sym _ | .float _ => none
  | _ :: _ :: _ => none

/-- The layout that a parameter's `byval(@L)` names. -/
abbrev byvalLayout? : List Attr → Option Name := markedLayout? "byval"

/-- The layout that a result's `sret(@L)` names. -/
abbrev sretLayout? : List Attr → Option Name := markedLayout? "sret"

/-- `[byval(@pair)]` names `pair` for a parameter and nothing for a
result, and the core's extension markers name no layout. -/
example : byvalLayout? [.app "byval" [.sym "pair"]] = some "pair" ∧
    sretLayout? [.app "byval" [.sym "pair"]] = none ∧ byvalLayout? [.word "sext"] = none := by
  decide

/-- The attributes that a call's markers `byval(i, @L)` give each of its `n`
arguments (#53, stage 7b): `[byval(@L)]`, the marker of a parameter, for
operand `i`, and none for an operand that no marker names. -/
def siteMarks (n : Nat) (bv : List (Nat × String)) : List (List Attr) :=
  (List.range n).map fun i =>
    bv.filterMap fun m => if m.1 = i then some (.app "byval" [.sym m.2]) else none

/-- A call with no markers marks none of its arguments. -/
theorem siteMarks_nil (n : Nat) : siteMarks n [] = (List.range n).map fun _ => [] := by
  simp [siteMarks]

/-- The place holds a marker of a copy: `byval(@L)` or `sret(@L)`. -/
def copyMarked (as : List Attr) : Bool :=
  (byvalLayout? as).isSome || (sretLayout? as).isSome

/-- The effects of a place of a signature, with attributes `as` and of type
`t`: a marked place of type `ptr<N>` may read, write and allocate in memory
`N` and may end in UB; any other place declares no effect. -/
def placeEffects (as : List Attr) : Ty → Effects Mem
  | .ptr n => if copyMarked as then
      { reads := .these [n], writes := .these [n], allocates := .these [n], mayUB := true }
    else {}
  | .int _ | .float _ _ => {}

/-- A place of type `ptr<0>` marked `sret(@pair)` touches memory 0 and may be
UB; the same place unmarked declares nothing. -/
example : placeEffects [.app "sret" [.sym "pair"]] (.ptr 0) =
      { reads := .these [0], writes := .these [0], allocates := .these [0], mayUB := true } ∧
    placeEffects [] (.ptr 0) = {} := by
  decide

end Koan.Core
