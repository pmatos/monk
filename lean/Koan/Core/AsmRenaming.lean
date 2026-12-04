import Koan.Core.AsmAccessRuns

/-!
# Assembly requests across allocation numberings

Observable requests already use external handles. Private keys and replies
use program allocation identities, so their operands, read snapshots and
references to entry allocations are transported by the same partial
one-to-one renaming. References to an allocation made by a response keep
their index among that response's own allocation actions.
-/

namespace Koan.Core

open Memory

variable {N : Type} (μ : Nat → N) (R : Renaming N)

/-- Rename a program pointer without replacing a defined dangling operand
with poison. Null provenance and the offset are part of the operand. -/
def asmRenamePtr (n : Nat) (p : Pointer) : Option Pointer := do
  match p.prov with
  | none => pure p
  | some a => return {p with prov := some (← R (μ n) a)}

def asmRenameValue : DVal CoreDialect → Option (DVal CoreDialect)
  | ⟨.ptr n, .value p⟩ => return ⟨.ptr n, (.value (← asmRenamePtr μ R n p) : PoisonOr Pointer)⟩
  | v => some v

def asmRenameUnit : WUnit → Option WUnit
  | .frag n (some a) o i => return .frag n (some (← R (μ n) a)) o i
  | u => some u

def AsmRead.rename (r : AsmRead N) : Option (AsmRead N) := do
  return ⟨r.memory, ← R r.memory r.alloc, ← r.units.mapM (asmRenameUnit μ R)⟩

def AsmKey.rename (k : AsmKey N) : Option (AsmKey N) := do
  return ⟨k.block, k.results, ← k.args.mapM (asmRenameValue μ R), ← k.reads.mapM (AsmRead.rename μ R)⟩

/-- External traversal order cannot change a keyed world answer. -/
def AsmKey.Under (k l : AsmKey N) : Prop :=
  ∃ renamed, k.rename μ R = some renamed ∧ renamed.Agrees l

def AsmRef.rename : AsmRef → Option AsmRef
  | .existing n a => return .existing n (← R (μ n) a)
  | .fresh i => some (.fresh i)

def AsmRef.renameOptional : Option AsmRef → Option (Option AsmRef)
  | none => some none
  | some ref => some <$> ref.rename μ R

def AsmUnit.rename : AsmUnit → Option AsmUnit
  | .frag n ref o i => return .frag n (← AsmRef.renameOptional μ R ref) o i
  | unit => some unit

def AsmAction.rename : AsmAction → Option AsmAction
  | .alloc n k al => some (.alloc n k al)
  | .store ref off units => return .store (← ref.rename μ R) off (← units.mapM (AsmUnit.rename μ R))
  | .free ref => return .free (← ref.rename μ R)

def AsmValue.rename : AsmValue → Option AsmValue
  | ⟨.ptr n, .value (ref, off)⟩ => return ⟨.ptr n, (.value (← AsmRef.renameOptional μ R ref, off) :
      PoisonOr (Option AsmRef × Int))⟩
  | value => some value

def AsmAnswer.rename (a : AsmAnswer) : Option AsmAnswer := do
  return ⟨← a.values.mapM (AsmValue.rename μ R), ← a.actions.mapM (AsmAction.rename μ R)⟩

def AsmResponse.rename : AsmResponse AsmAnswer → Option (AsmResponse AsmAnswer)
  | .ub reason => some (.ub reason)
  | .returned answer => .returned <$> answer.rename μ R

/-- Matching worlds use one correspondence for all keys, including repeated
uses at other positions or inside callees. Different raw IDs can therefore
name the same operand, stored fragment, or entry allocation in a reply. -/
def AsmOracle.Matches (src dst : AsmOracle N) : Prop :=
  ∀ k l, k.Under μ R l → (src.answer k).bind (AsmResponse.rename μ R) = dst.answer l

theorem AsmOracle.Matches.answer {src dst : AsmOracle N} (paired : src.Matches μ R dst)
    {k l} (related : k.Under μ R l) {a} (target : dst.answer l = some a) :
    ∃ b, src.answer k = some b ∧ b.rename μ R = some a :=
  Option.bind_eq_some_iff.mp ((paired k l related).trans target)

/-- The ordered external handles give matching capabilities to the same
objects even when the source and target number allocations differently. -/
def AsmHandlesUnder (xs ys : List (N × AllocId)) : Prop :=
  xs.mapM (fun (n,a) => (n, ·) <$> R n a) = some ys

/-- Test the actual pair of requests and the entry and temporary capabilities.
The caller supplies the same renaming through nested evaluations. Keyed
agreement preserves typed dangling operands as well as readable contents. -/
structure AsmAccessUnder [DecidableEq N] {w : N → Nat} (b : AsmBlock) (rs : List Ty)
    (xs ys : List (DVal CoreDialect)) (s t : TraceState N w) : Prop where
  injective : R.Injective
  operands : xs.mapM (asmRenameValue μ R) = some ys
  escaped : AsmHandlesUnder R s.escaped t.escaped
  view : AsmHandlesUnder R (asmView μ b.decl.effects.reads s xs).escaped
    (asmView μ b.decl.effects.reads t ys).escaped
  ordered : b.decl.effects.observable = true →
    asmRequest μ b rs xs (asmView μ b.decl.effects.reads s xs) =
      asmRequest μ b rs ys (asmView μ b.decl.effects.reads t ys)
  keyed : b.decl.effects.observable = false →
    (asmKey μ b rs xs (asmView μ b.decl.effects.reads s xs)).Under μ R
      (asmKey μ b rs ys (asmView μ b.decl.effects.reads t ys))

end Koan.Core
