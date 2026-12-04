import Koan.Core.AsmNoWorld

/-!
# Executing an assembly response

A finite keyed script gives a partial oracle. Looking up an unobservable
instruction does not consume any ordered answer. For observable instructions
the caller supplies the next response. Both use the same permission checks,
pointer resolution and result types as the set of possible world answers.
-/

namespace Koan.Core

open Memory

variable {N : Type} [DecidableEq N] {w : N → Nat}

@[instance_reducible] def asmValueDecidableEq (t : Ty) : DecidableEq (toType t) := by
  cases t <;> dsimp [toType, TyDenote.toType, Ty.toType] <;> infer_instance

attribute [local instance] asmValueDecidableEq

instance asmKeyAgreementDecidable (k l : AsmKey N) : Decidable (k.Agrees l) :=
  inferInstanceAs (Decidable (k.block = l.block ∧ _ ∧ k.args = l.args ∧ k.reads.Perm l.reads))

omit [DecidableEq N] in
theorem AsmKey.Agrees.symm {k l : AsmKey N} (h : k.Agrees l) : l.Agrees k :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩

omit [DecidableEq N] in
theorem AsmKey.Agrees.trans {k l m : AsmKey N} (h : k.Agrees l) (g : l.Agrees m) : k.Agrees m :=
  ⟨h.1.trans g.1, h.2.1.trans g.2.1, h.2.2.1.trans g.2.2.1, h.2.2.2.trans g.2.2.2⟩

abbrev AsmEntry (N : Type) := AsmKey N × AsmResponse AsmAnswer

/-- Predicates for equal keys select the very same table entry. -/
def AsmOracle.ofTable (entries : List (AsmEntry N)) : AsmOracle N where
  answer k := (entries.find? (fun p => decide (k.Agrees p.1))).map Prod.snd
  agrees := by
    intro k l h
    have same : (fun p : AsmEntry N => decide (k.Agrees p.1)) = (fun p => decide (l.Agrees p.1)) := by
      funext p
      exact decide_eq_decide.mpr ⟨h.symm.trans, h.trans⟩
    rw [same]

/-- Add one distinct key. A repeated entry is an ambiguous script even if
the two spellings order their read allocations differently. -/
def insertAsmEntry (entries : List (AsmEntry N)) (entry : AsmEntry N) : Except String (List (AsmEntry N)) :=
  if entries.any (fun p => decide (entry.1.Agrees p.1)) then .error "repeated assembly key"
  else .ok (entry :: entries)

abbrev AsmResult (N : Type) (w : N → Nat) :=
  Except String (List (DVal CoreDialect) × TraceState N w)

/-- A permitted program fault remains distinct from an inadmissible response. -/
def runAsmResponse (b : AsmBlock) (accept : α → Option β) : AsmResponse α → Option (Except String β)
  | .ub r => if b.decl.effects.mayUB then some (.error r) else none
  | .returned a => Except.ok <$> accept a

/-- An operation asks either the ordered cursor or the keyed table for a
specific typed response. Its continuation consumes that response once. -/
inductive AsmStep (N : Type) (w : N → Nat) where
  | ordered (event : AsmRequest) (resume : AsmTraceAnswer → Option (AsmResult N w))
  | keyed (key : AsmKey N) (resume : AsmResponse AsmAnswer → Option (AsmResult N w))

def asmStep (μ : Nat → N) (b : AsmBlock) (rs : List Ty) (args : List (DVal CoreDialect))
    (s : TraceState N w) : AsmStep N w :=
  let view := asmView μ b.decl.effects.reads s args
  if b.decl.effects.observable then
    .ordered (asmRequest μ b rs args view) (runAsmResponse b (answerAsm μ b rs args s view))
  else .keyed (asmKey μ b rs args view) (runAsmResponse b (answerPureAsm μ b rs args s view))

/-- Record the chosen acts and the state produced by resuming this operation. -/
def asmEnd (tr : List (Act AsmRequest AsmTraceAnswer)) :
    AsmResult N w → TraceEnd (Act AsmRequest AsmTraceAnswer) (TraceState N w) (List (DVal CoreDialect))
  | .error r => .error (r, tr)
  | .ok (vs, after) => .ok (vs, tr, after)

/-- All legal answers to this executable suspension. A keyed answer's memory
actions are checked by its continuation in the current state. -/
def AsmStep.admits (oracle : AsmOracle N)
    (out : TraceEnd (Act AsmRequest AsmTraceAnswer) (TraceState N w) (List (DVal CoreDialect))) : AsmStep N w → Prop
  | .ordered event resume => ∃ a r, resume a = some r ∧ out = asmEnd [⟨event, a⟩] r
  | .keyed key resume => ∃ a r, oracle.answer key = some a ∧ resume a = some r ∧ out = asmEnd [] r

/-- Executing the suspension has exactly the paths of the relational rule. -/
theorem asmStep_admits (μ : Nat → N) (oracle : AsmOracle N) (b : AsmBlock)
    (rs : List Ty) (args : List (DVal CoreDialect)) (s : TraceState N w) (out) :
    (asmStep μ b rs args s).admits oracle out ↔ traceAsm μ oracle b rs args s out := by
  let view := asmView μ b.decl.effects.reads s args
  cases ho : b.decl.effects.observable <;> simp only [asmStep, traceAsm, ho, Bool.false_eq_true,
    ↓reduceIte, AsmStep.admits]
  · cases hk : oracle.answer (asmKey μ b rs args view) with
    | none => simp
    | some a =>
      simp only [Option.some.injEq]
      cases a with
      | ub r => cases hu : b.decl.effects.mayUB <;> simp [hu, runAsmResponse, asmEnd]
      | returned a =>
        cases hr : answerPureAsm μ b rs args s (asmView μ b.decl.effects.reads s args) a with
        | none => simp [hr, runAsmResponse]
        | some val =>
          rcases val with ⟨vs, st⟩
          simp [hr, runAsmResponse, asmEnd]
          exact ⟨fun h => ⟨vs, st, ⟨rfl, rfl⟩, h⟩, fun ⟨_, _, ⟨rfl, rfl⟩, h⟩ => h⟩
  · constructor
    · rintro ⟨a, result, h, rfl⟩
      cases a with
      | ub r =>
        cases hu : b.decl.effects.mayUB <;> simp [hu, runAsmResponse] at h
        cases h
        exact .inr ⟨r, rfl, rfl⟩
      | returned a =>
        cases hr : answerAsm μ b rs args s (asmView μ b.decl.effects.reads s args) a with
        | none => simp [runAsmResponse, hr] at h
        | some val =>
          rcases val with ⟨vs, st⟩
          simp [runAsmResponse, hr] at h
          cases h
          exact .inl ⟨a, vs, st, hr, rfl⟩
    · rintro (⟨a, vs, st, hr, rfl⟩ | ⟨r, hu, rfl⟩)
      · exact ⟨.returned a, .ok (vs, st), by simp [runAsmResponse, hr], rfl⟩
      · exact ⟨.ub r, .error r, by simp [runAsmResponse, hu], rfl⟩

end Koan.Core
