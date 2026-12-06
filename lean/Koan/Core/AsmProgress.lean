import Koan.Core.AsmValueLaws
import Koan.Core.Unlawful
import Koan.Execution.MemoryTotal

/-!
# Assembly's progress and poison obligations

Every instruction admits a well-typed answer without memory actions. Choose
zero bits or a pointer without provenance for defined operands and poison for
poison operands. These witnesses apply to both ordered and keyed assembly. So the op has an
outcome from every memory and returns on defined operands, and on a poison
operand every admissible answer has only poison results
(`asm_memPropagates`).
-/

namespace Koan.Core

open Memory

def asmWitness (poison : Bool) : (t : Ty) → ⟦t⟧
  | .int _ => if poison then .poison else .value 0
  | .float _ _ => if poison then .poison else .value 0
  | .ptr _ => if poison then .poison else .value ⟨none, 0⟩

def asmWitnesses (poison : Bool) : (ts : List Ty) → HVector toType ts
  | [] => .nil
  | t :: ts => .cons (asmWitness poison t) (asmWitnesses poison ts)

def asmKeyWitness (poison : Bool) : (t : Ty) → t.asmValue
  | .int _ => if poison then .poison else .value 0
  | .float _ _ => if poison then .poison else .value 0
  | .ptr _ => if poison then .poison else .value (none, 0)

variable {N : Type} [DecidableEq N] {w : N → Nat} (μ : Nat → N)

theorem asmWitnesses_resolve (s : TraceState N w) (k : Nat) (poison : Bool) (ts : List Ty) :
    (ts.map fun t => (⟨t, asmKeyWitness poison t⟩ : AsmValue)).mapM (AsmValue.resolve μ k s) =
      some (asmWitnesses poison ts).toDVals := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons, List.mapM_cons, ih]
    cases t <;> cases poison <;> rfl

theorem asmWitnesses_pointers (s : TraceState N w) (poison : Bool) (ts : List Ty) :
    (HasPtrs.ptrs (asmWitnesses poison ts).toDVals).all (fun q => (s.fromWorldPtr μ q.1 q.2).isSome) = true ∧
    HasPtrs.map (s.fromWorldPtr μ) (asmWitnesses poison ts).toDVals = (asmWitnesses poison ts).toDVals := by
  induction ts with
  | nil => exact ⟨rfl, rfl⟩
  | cons t ts ih =>
    have ⟨admit, mapped⟩ := ih
    constructor
    · cases t <;> cases poison <;> exact admit
    · cases t <;> cases poison <;> exact congrArg (_ :: ·) mapped

theorem asmWitnesses_reply (s : TraceState N w) (poison : Bool) (ts : List Ty) :
    readReply μ s ts (asmWitnesses poison ts).toDVals = some (asmWitnesses poison ts).toDVals := by
  obtain ⟨h, m⟩ := asmWitnesses_pointers μ s poison ts
  simp only [readReply, HVector.toDVals_types, h, and_self, ↓reduceIte, m]

theorem asmWitnesses_all (ts : List Ty) : (asmWitnesses true ts).toDVals.all asmPoisoned = true := by
  induction ts with
  | nil => rfl
  | cons t _ ih => cases t <;> exact ih

theorem asmWitnesses_clean (ts : List Ty) : (asmWitnesses false ts).toDVals.any asmPoisoned = false := by
  induction ts with
  | nil => rfl
  | cons t _ ih => cases t <;> exact ih

/-- The selected witness passes the actual result check, regardless of which
operands of other types made the computation poison. -/
theorem finishAsm_witness (b : AsmBlock) (rs : List Ty) (args : List (DVal CoreDialect))
    (s view : TraceState N w) :
    ∃ final, finishAsm μ b rs args s view view (asmWitnesses (args.any asmPoisoned) rs).toDVals =
      some ((asmWitnesses (args.any asmPoisoned) rs).toDVals, final) := by
  unfold finishAsm
  rw [asmWitnesses_reply]
  cases h : args.any asmPoisoned with
  | false =>
    simp only [Option.bind_eq_bind, Option.bind_some, Bool.false_eq_true, ↓reduceIte]
    rw [asmWitnesses_clean rs, Bool.not_false, Bool.or_true]
    exact ⟨_, rfl⟩
  | true =>
    simp only [Option.bind_eq_bind, Option.bind_some, ↓reduceIte]
    rw [asmWitnesses_all rs]
    exact ⟨_, rfl⟩

/-- An oracle that always gives the same answer is a lawful keyed world. -/
def AsmOracle.constant (a : AsmResponse AsmAnswer) : AsmOracle N :=
  ⟨fun _ => some a, fun _ => rfl⟩

/-- One complete world that answers every keyed request, including requests
of different result signatures or with different poison obligations. Its
replies perform no memory actions. -/
def AsmOracle.witness : AsmOracle N where
  answer k := some (.returned ⟨k.results.map (fun t => ⟨t, asmKeyWitness (k.args.any asmPoisoned) t⟩), []⟩)
  agrees h := by rw [h.2.1, h.2.2.1]

/-- Every actual assembly site has a returning execution under the same
fixed witness world. The choice of oracle precedes all sites and calls. -/
theorem traceAsm_witness (b : AsmBlock) (rs : List Ty) (args : List (DVal CoreDialect))
    (s : TraceState N w) : ∃ final tr, traceAsm μ AsmOracle.witness b rs args s
      (.ok ((asmWitnesses (args.any asmPoisoned) rs).toDVals, tr, final)) := by
  let view := asmView μ b.decl.effects.reads s args
  let vs := asmWitnesses (args.any asmPoisoned) rs
  obtain ⟨final, acted⟩ := finishAsm_witness μ b rs args s view
  refine ⟨final, if b.decl.effects.observable then
    [⟨asmRequest μ b rs args view, .returned (vs.toDVals, [])⟩] else [], ?_⟩
  unfold traceAsm
  cases ho : b.decl.effects.observable with
  | true =>
    simp only [↓reduceIte]
    exact .inl ⟨(vs.toDVals, []), _, final, acted, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨_, final, ?_, rfl⟩
    change ((rs.map (fun t => (⟨t, asmKeyWitness (args.any asmPoisoned) t⟩ : AsmValue))).mapM
      (AsmValue.resolve μ view.escaped.length view)).bind _ = _
    rw [asmWitnesses_resolve]; exact acted

theorem asmMemoryStep_returns (b : AsmBlock) (ts rs : List Ty) (args : HVector toType ts)
    (S : Memories N w) : ∃ after, asmMemoryStep μ b ts rs args S
      (.ok (asmWitnesses (args.toDVals.any asmPoisoned) rs, after)) := by
  obtain ⟨final, tr, path⟩ := traceAsm_witness μ b rs args.toDVals (.init S)
  exact ⟨final.mem, final, ⟨AsmOracle.witness, tr, path⟩, rfl⟩

theorem asm_memTotal (b : AsmBlock) (ts rs : List Ty) : MemTotal (d := CoreDialect) (.asmBlock b ts rs) := by
  intro N _ lay ρ L args
  refine ⟨fun _ S => ?_, fun h => nomatch h⟩
  obtain ⟨after, path⟩ := asmMemoryStep_returns ρ b ts rs args S
  exact ⟨_, path⟩

theorem asm_memReturnsOnDefined (b : AsmBlock) (ts rs : List Ty) :
    MemReturnsOnDefined (d := CoreDialect) (.asmBlock b ts rs) := by
  intro N _ lay ρ L
  let args := asmWitnesses false ts
  let S : Memories N (unitsOf lay) := Memories.empty.enter
  obtain ⟨after, path⟩ := asmMemoryStep_returns ρ b ts rs args S
  exact ⟨args, fun hp => Bool.noConfusion ((asmWitnesses_clean ts).symm.trans ((asmAnyPoison_iff args).mpr hp)),
    S, _, after, List.cons_ne_nil _ _, path⟩

theorem asmPoisoned_all {ts : List Ty} (vs : HVector toType ts) :
    vs.toDVals.all asmPoisoned = true ↔ vs.All TyPoison.IsPoison := by
  induction vs with
  | nil => exact ⟨fun _ => trivial, fun _ => rfl⟩
  | @cons t _ v vs ih =>
    simp only [HVector.toDVals, List.all_cons, Bool.and_eq_true, HVector.All, ih]
    exact and_congr (asmPoisoned_iff ⟨t, v⟩) Iff.rfl

theorem asmMemoryStep_ub_iff (b : AsmBlock) (ts rs : List Ty) (args : HVector toType ts)
    (S : Memories N w) (r : String) : asmMemoryStep μ b ts rs args S (.ub r) ↔ b.decl.effects.mayUB = true := by
  constructor
  · rintro ⟨oracle, tr, path⟩
    exact traceAsm_ub_effect μ path
  · intro hub
    let oracle : AsmOracle N := .constant (.ub r)
    let s := TraceState.init S
    let args' := args.toDVals
    let event := asmRequest μ b rs args' (asmView μ b.decl.effects.reads s args')
    refine ⟨oracle, if b.decl.effects.observable then [⟨event, .ub r⟩] else [], ?_⟩
    change traceAsm μ oracle b rs args' s _
    unfold traceAsm
    cases b.decl.effects.observable <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ⟨hub, rfl⟩
    · exact .inr ⟨r, hub, rfl⟩

theorem asm_memPropagates (b : AsmBlock) (ts rs : List Ty) :
    MemPropagatesPoison (d := CoreDialect) (.asmBlock b ts rs) where
  poisonOut lay ρ L args hp S vs S' acted := by
    change asmMemoryStep ρ b ts rs args S (.ok (vs, S')) at acted
    obtain ⟨st, ⟨oracle, tr, path⟩, _⟩ := acted
    have allowed : (if args.toDVals.any asmPoisoned then vs.toDVals.all asmPoisoned else
        b.decl.effects.mayPoison || !vs.toDVals.any asmPoisoned) = true := traceAsm_values ρ path
    rw [ite_eq_left ((asmAnyPoison_iff args).mpr hp)] at allowed
    exact (asmPoisoned_all vs).mp allowed
  ubByOwnRules lay ρ L args S r _ acted := by
    change asmMemoryStep ρ b ts rs args S (.ub r) at acted
    exact ⟨Unlawful.fillZero args, Unlawful.fillZero_fills args, r,
      (asmMemoryStep_ub_iff ρ b ts rs _ S r).mpr ((asmMemoryStep_ub_iff ρ b ts rs args S r).mp acted)⟩

end Koan.Core
