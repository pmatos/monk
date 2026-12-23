import Koan.Execution.Frame
import Koan.Syntax.FuncAttrs

/-!
# The external-call rule

A call may name an external declaration: a function that monk did not
compile, which the module names by a symbol and a signature, with no body
(ADR-2026-11-09-1547). The run cannot run such a callee. It hands the call
to the _external-call rule_ instead, a part of the semantics of its own,
beside the rules of ops, given the declaration's symbol, the call's
arguments and its result types. The human ruled this on 2026-11-21, on
#51 (Q1): one `call` op, and a call to a declaration goes to this rule.
An indirect call (#48) whose pointer names a declaration reuses it, with
the symbol it picks when it runs.

The rule gives the call's results, each with its type. The run takes one
step for it, as for an op that runs by its own rule, and checks that the
results have the call's result types, as it checks the values a callee
returns.

What the rule does depends on the layer:

* In the layers with no world, the set monad and the layer with memory,
  an external call is UB, as a stand-in. No outside code exists there to
  answer it. Every guarantee of those layers keeps its statement and
  stays true, but says nothing of code that calls outside the module: the
  guarantees over traced runs are the ones that cover external calls. The
  human ruled this on 2026-11-21, on #51 (Q2). Rejected: any results and
  any memories, which give a call infinitely many outcomes, against the
  finiteness that congruence in the callee needs; and guarantees with
  memory that cover only modules that call no declaration.
* In the traced layer the dialect gives the rule: it is the dialect's
  semantics there (`DialectTrace`), where the world answers an external
  call.

Since a stand-in that is UB is refined by every computation, a statement
that reads it as a source says nothing of external calls; the warning on
`call` in the core's section on calls applies to it too.
-/

namespace Koan

variable {d : Dialect} [TyDenote d.Ty]

/-- The external-call rule of the dialect `d` in the monad `m`:
`extCall g args rs` calls the external declaration `g` on the arguments
`args`, each with its type, for results of the types `rs`, and gives the
results, each with its type. -/
class DialectExtCall (d : Dialect) [TyDenote d.Ty] (m : Type → Type) where
  extCall : Name → List (DVal d) → List d.Ty → m (List (DVal d))

/-- A dialect's semantics in the monad `m` with its external-call rule
there: what a layer whose rule is the dialect's gives, as the traced
layer does. -/
class DialectRun (d : Dialect) [TyDenote d.Ty] [DialectSignature d] (m : Type → Type) extends
    DialectDenote d m, DialectExtCall d m

/-- The reason of the UB that an external call is in the layers with no
world. -/
def extCallUB : String := "an external call has no meaning without a world"

/-- The distinct stand-in for a volatile load or store in an interpreter
without a world. The traced interpreter uses the volatile request instead. -/
def volatileAccessUB : String := "a volatile access has no meaning without a world"

/-- These two world-free UB outcomes stand in for behavior that requires
a world. Neither is a fault that an actual traced execution must reach. -/
def IsWorldStandIn (reason : String) : Prop :=
  reason = extCallUB ∨ reason = volatileAccessUB

/-- In the set monad, which has no world, an external call is UB. -/
instance : DialectExtCall d SetM := ⟨fun _ _ _ => MonadUB.ub extCallUB⟩

/-- In the set monad, an external call is UB. -/
theorem extCall_setM (g : Name) (args : List (DVal d)) (rs : List d.Ty) :
    DialectExtCall.extCall (m := SetM) g args rs = MonadUB.ub extCallUB := rfl

variable [DecidableEq d.Ty]

/-- An external declaration accepts a call on operands of the types `ts`
for results of the types `rs`: its parameter types start `ts`, and are
all of them unless it ends in `...`, and its result types are `rs`. -/
def Extern.accepts (e : Extern d) (ts rs : List d.Ty) : Bool :=
  acceptsCall (d := d) ts rs (e.params.map (·.2)) e.results e.variadic

/-- The module `M` declares the symbol `g` as an external declaration that
accepts a call on operands of the types `ts` for results of the types
`rs`. -/
def Module.declares (M : Module d) (g : Name) (ts rs : List d.Ty) : Bool :=
  M.items.any fun i => match i.extern? with
    | some e => e.name == g && e.accepts ts rs
    | none => false

/-- The declaration that the module `M` gives the symbol `g` for a call on
operands of the types `ts` for results of the types `rs`: the first external
declaration named `g` that accepts the call, if any. The interpreter runs
an external call through the declaration it finds, since the call's frame
depends on the declaration's signature (#53, stage 3c-3). -/
def Module.externOf? (M : Module d) (g : Name) (ts rs : List d.Ty) : Option (Extern d) :=
  M.items.findSome? fun i => match i.extern? with
    | some e => if e.name == g && e.accepts ts rs then some e else none
    | none => none

/-- The declaration that the module `M` gives the symbol `g` at a call on
operands of the types `ts` for results of the types `rs` that marks its
arguments with the attributes `site`: the declaration `externOf?` finds,
with a parameter for each extra operand that carries the call's markers
(`Extern.atSite`). -/
def Module.externAt? (M : Module d) (g : Name) (ts rs : List d.Ty) (site : List (List Attr)) :
    Option (Extern d) :=
  (M.externOf? g ts rs).map (·.atSite ts site)

omit [TyDenote d.Ty] in
/-- A declaration that `externOf?` finds is an external item of the
module. -/
theorem Module.externOf?_some_mem {M : Module d} {g : Name} {ts rs : List d.Ty} {e : Extern d}
    (h : M.externOf? g ts rs = some e) : ∃ i ∈ M.items, i.extern? = some e := by
  unfold Module.externOf? at h
  obtain ⟨l₁, i, l₂, hmem, hf, _⟩ := List.findSome?_eq_some_iff.mp h
  refine ⟨i, ?_, ?_⟩
  · rw [hmem]; exact List.mem_append_right _ (List.mem_cons_self)
  · revert hf
    split
    · next e' he' =>
      split
      · next _ =>
        intro hf
        have heq : e' = e := Option.some.inj hf
        rw [heq] at he'
        exact he'
      · intro hf; cases hf
    · intro hf; cases hf

omit [TyDenote d.Ty] in
/-- The symbol of the declaration that `externOf?` finds is the call's
symbol. -/
theorem Module.externOf?_name {M : Module d} {g : Name} {ts rs : List d.Ty} {e : Extern d}
    (h : M.externOf? g ts rs = some e) : e.name = g := by
  unfold Module.externOf? at h
  obtain ⟨l₁, i, l₂, _hmem, hf, _⟩ := List.findSome?_eq_some_iff.mp h
  revert hf
  split
  · next e' he' =>
    split
    · next hcond =>
      intro hf
      have heq : e' = e := Option.some.inj hf
      rw [heq] at hcond
      have hboth := (Bool.and_eq_true _ _).mp hcond
      exact beq_iff_eq.mp hboth.1
    · intro hf; cases hf
  · intro hf; cases hf

omit [TyDenote d.Ty] in
/-- The symbol of the declaration that `externAt?` finds is the call's
symbol. -/
theorem Module.externAt?_name {M : Module d} {g : Name} {ts rs : List d.Ty}
    {site : List (List Attr)} {e : Extern d} (h : M.externAt? g ts rs site = some e) : e.name = g := by
  obtain ⟨e₀, h₀, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [Extern.atSite_name]; exact Module.externOf?_name h₀

omit [TyDenote d.Ty] in
/-- Modules that give a symbol the same declarations give it the same
declarations at every call. -/
theorem Module.externAt?_congr {M M' : Module d}
    (h : ∀ g ts rs, M.externOf? g ts rs = M'.externOf? g ts rs) (g : Name) (ts rs : List d.Ty)
    (site : List (List Attr)) : M.externAt? g ts rs site = M'.externAt? g ts rs site := by
  simp only [Module.externAt?, h]

end Koan
