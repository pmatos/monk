import Koan.Syntax.Module

/-!
The attributes of a function's signature. A function holds a list of
attributes for each of its first parameters, or results, and none for the
rest, with no empty list at the end, so a function that carries none holds
an empty list (ADR-2026-11-21-1307). The text writes the attributes of
every place, and decoding gives back that short form. An external
declaration holds them in the same way, and writes the header of a
function with no blocks. At a call that marks its extra operands, the
declaration at the call has a parameter for each of them, with the call's
attributes (`Extern.atSite`).
-/

namespace Koan

variable {d : Dialect}

/-- The attributes of each of `n` places, a parameter's or a result's, from
a list that may leave out the empty lists at its end. -/
def padAttrs (n : Nat) (as : List (List Attr)) : List (List Attr) :=
  (List.range n).map (as.getD · [])

/-- A list of attributes for each place without the empty lists at its
end. -/
def trimAttrs (as : List (List Attr)) : List (List Attr) :=
  (as.reverse.dropWhile List.isEmpty).reverse

/-- A list of attributes for each of at most `n` places that leaves out the
empty lists at its end: the form a function holds. -/
def AttrsTrimmed (n : Nat) (as : List (List Attr)) : Prop :=
  as.length ≤ n ∧ ∀ a ∈ as.getLast?, a.isEmpty = false

instance (n : Nat) (as : List (List Attr)) : Decidable (AttrsTrimmed n as) :=
  match h : as.getLast? with
  | none => decidable_of_iff (as.length ≤ n) (by simp [AttrsTrimmed, h])
  | some a => decidable_of_iff (as.length ≤ n ∧ a.isEmpty = false) (by simp [AttrsTrimmed, h])

/-- The attributes of each of a function's parameters. -/
def Func.paramAttrsAll (f : Func d) : List (List Attr) := padAttrs f.params.length f.paramAttrs

/-- The attributes of each of a function's results. -/
def Func.resultAttrsAll (f : Func d) : List (List Attr) :=
  padAttrs f.results.length f.resultAttrs

/--
Whether every extension marker of the caller's results, `some true` to
extend by sign and `some false` with zeros, appears on the callee's result
at the same place, with the same extension. A callee may mark a result that
the caller does not: the caller's caller then reads an unmarked result.
-/
def markersAgree : List (Option Bool) → List (Option Bool) → Bool
  | [], _ => true
  | none :: as, bs => markersAgree as bs.tail
  | some m :: as, bs =>
    (match bs with | b :: _ => b == some m | [] => false) && markersAgree as bs.tail

/-- The function whose header an external declaration writes: its symbol
and its signature, with a body of no blocks. -/
def Extern.func (e : Extern d) : Func d :=
  ⟨e.name, e.params, e.results, ⟨none, []⟩, e.paramAttrs, e.resultAttrs, e.variadic, .internal⟩

/-- A signature is _marked_ when a place of it carries an attribute. The
call hooks of #53 act on such a place; a signature that carries none runs
as it did before the hooks. -/
def Func.marked (f : Func d) : Bool :=
  (f.paramAttrs ++ f.resultAttrs).any fun as => !as.isEmpty

/-- An external declaration is marked when its signature is. -/
def Extern.marked (e : Extern d) : Bool := e.func.marked

/-- The declaration `e` at a call on operands of the types `ts` that marks
its arguments with the attributes `site`, one list for each operand. An
extra operand of a call to a variadic declaration has no parameter to carry
a marker, so the call carries it (#53, stage 7b). The declaration at the
call has a parameter for each extra operand, with the call's attributes for
it, and accepts no more. A call that marks no extra operand gives `e`. -/
def Extern.atSite (e : Extern d) (ts : List d.Ty) (site : List (List Attr)) : Extern d :=
  if (site.drop e.params.length).all List.isEmpty then e
  else { e with
    params := e.params ++ (ts.drop e.params.length).map ("", ·)
    paramAttrs := padAttrs e.params.length e.paramAttrs ++ site.drop e.params.length
    variadic := false }

/-- The declaration at a call has the declaration's symbol. -/
@[simp] theorem Extern.atSite_name (e : Extern d) (ts : List d.Ty) (site : List (List Attr)) :
    (e.atSite ts site).name = e.name := by
  unfold Extern.atSite; split <;> rfl

/-- A call that marks no operand gives the declaration itself. -/
@[simp] theorem Extern.atSite_nil (e : Extern d) (ts : List d.Ty) : e.atSite ts [] = e := by
  simp [Extern.atSite]

end Koan
