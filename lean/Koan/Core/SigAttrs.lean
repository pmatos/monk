import Koan.Core.CallMarkers
import Koan.Validation.Scope

/-!
# The attributes of a signature

The core reads two kinds of marker after the type of a parameter or a
result. An integer narrower than 32 bits may carry one extension marker,
`sext` or `zext` (ADR-2026-11-09-1547): a marked parameter is extended by
the caller and a marked result by the callee, to 32 bits, by its sign with
`sext` and with zeros with `zext`. A pointer may carry one marker that
passes an aggregate by value (#53, ADR-2026-11-09-1550): `byval(@L)` on a
parameter and `sret(@L)` on a result, where `@L` names a layout of the
function's table over the pointer's memory. An `sret` result is the
function's only result, as in C (the human's ruling of 2026-12-05 on #53,
Q3 A). The section on the copies of a call's aggregates gives the two
markers their meaning. No other type carries an attribute.
-/

namespace Koan.Core

/-- Whether a marker names a layout of the table over the memory `n`: the
layout `o` names, when there is one, is one of `layouts` and lies in `n`. -/
def layoutOver (layouts : Name → Option LayoutRef) (n : Nat) : Option Name → Bool
  | some l => match layouts l with
    | some r => r.mem == n
    | none => false
  | none => false

/--
Whether a parameter or a result of a core type may carry the attributes
`as` after its type, at the place `p` of a function whose table has the
layouts `layouts`: none; one extension marker on an integer narrower than
32 bits; `byval(@L)` on a parameter of type `ptr<N>`; or `sret(@L)` on the
only result of a function, of type `ptr<N>`, when `@L` is a layout of the
table over the memory `N`.
-/
def Ty.sigAttrsAllowed (layouts : Name → Option LayoutRef) : SigPlace → Ty → List Attr → Bool
  | _, _, [] => true
  | _, .int w, [.word m] => decide (w < 32) && (m == "sext" || m == "zext")
  | .param, .ptr n, as => layoutOver layouts n (byvalLayout? as)
  | .result c, .ptr n, as => c == 1 && layoutOver layouts n (sretLayout? as)
  | _, _, _ => false

/-- A table whose one layout, `@pair`, lies in memory 0. -/
def pairTable (s : Name) : Option LayoutRef :=
  if s = "pair" then some ⟨0, [none, none]⟩ else none

/-- `byval(@pair)` passes a `ptr` parameter by value, and `sret(@pair)` the
one result of type `ptr`; neither marks a place of the wrong kind, a
pointer of another memory, a result beside another, or an unknown layout. -/
example :
    Ty.sigAttrsAllowed pairTable .param (.ptr 0) [.app "byval" [.sym "pair"]] = true ∧
    Ty.sigAttrsAllowed pairTable (.result 1) (.ptr 0) [.app "sret" [.sym "pair"]] = true ∧
    Ty.sigAttrsAllowed pairTable (.result 1) (.ptr 0) [.app "byval" [.sym "pair"]] = false ∧
    Ty.sigAttrsAllowed pairTable .param (.ptr 0) [.app "sret" [.sym "pair"]] = false ∧
    Ty.sigAttrsAllowed pairTable (.result 2) (.ptr 0) [.app "sret" [.sym "pair"]] = false ∧
    Ty.sigAttrsAllowed pairTable .param (.ptr 1) [.app "byval" [.sym "pair"]] = false ∧
    Ty.sigAttrsAllowed pairTable .param (.ptr 0) [.app "byval" [.sym "nope"]] = false ∧
    Ty.sigAttrsAllowed pairTable .param (.int 8) [.word "sext"] = true := by
  decide

/-- A marker that names a layout of the table names one. -/
theorem layoutOver_some {layouts : Name → Option LayoutRef} {n : Nat} {o : Option Name}
    (h : layoutOver layouts n o = true) : ∃ l, o = some l := by
  cases o with
  | none => cases h
  | some l => exact ⟨l, rfl⟩

/-- The arguments that name a layout are the one symbol `@L`. -/
theorem layoutArg?_eq {args : List Attr} {l : Name} (h : layoutArg? args = some l) :
    args = [.sym l] := by
  match args with
  | [] => cases h
  | a :: [] =>
    cases a with
    | sym l' => cases h; rfl
    | word _ | int _ | str _ | app _ _ | float _ => cases h
  | _ :: _ :: _ => cases h

/-- The attributes that name a layout through the marker `w` are the one
marker `w(@L)`. -/
theorem markedLayout?_eq {w : String} {as : List Attr} {l : Name}
    (h : markedLayout? w as = some l) : as = [.app w [.sym l]] := by
  match as with
  | [] => cases h
  | a :: [] =>
    cases a with
    | app h' args =>
      simp only [markedLayout?] at h
      split at h
      · rename_i hw
        subst hw
        rw [layoutArg?_eq h]
      · cases h
    | word _ | int _ | str _ | sym _ | float _ => cases h
  | _ :: _ :: _ => cases h

/-- A marker that passes an aggregate by value can be written. -/
theorem markedLayout?_writable {w : String} (hw : isWord w) {as : List Attr} {l : Name}
    (h : markedLayout? w as = some l) : Attr.AllWritable as := by
  rw [markedLayout?_eq h]
  exact ⟨⟨hw, trivial, trivial⟩, trivial⟩

/-- The attributes that a place allows can be written. -/
theorem Ty.sigAttrsAllowed_writable {layouts : Name → Option LayoutRef} {p : SigPlace}
    {t : Ty} {as : List Attr} (h : Ty.sigAttrsAllowed layouts p t as = true) :
    Attr.AllWritable as := by
  unfold Ty.sigAttrsAllowed at h
  split at h
  · trivial
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h
    rcases h.2 with rfl | rfl <;> exact ⟨rfl, trivial⟩
  · obtain ⟨l, hl⟩ := layoutOver_some h
    exact markedLayout?_writable (by decide) hl
  · simp only [Bool.and_eq_true] at h
    obtain ⟨l, hl⟩ := layoutOver_some h.2
    exact markedLayout?_writable (by decide) hl
  · cases h

end Koan.Core
