import Koan.Core.AsmPrimitive
import Koan.Core.AsmConsume

/-!
# Resuming a typed assembly instruction

A scripted answer is checked at the actual result types before it returns to
the saved instruction pointer. Re-indexing its list of values preserves every
value. The final typed result and every reported program UB are paths of the
same typed relational rule that the interpreter installs.
-/

namespace Koan.Core

/-- A list of dynamically typed core values, indexed by the types it carries. -/
def asmVector : (values : List (DVal CoreDialect)) → HVector toType (values.map (·.1))
  | [] => .nil
  | ⟨_, v⟩ :: vs => .cons v (asmVector vs)

theorem asmVector_values (values : List (DVal CoreDialect)) : (asmVector values).toDVals = values := by
  induction values with
  | nil => rfl
  | cons v vs ih => cases v; exact congrArg (_ :: ·) ih

/-- The extra type index required by the general machine handler. -/
def asmVector? (types : List Ty) (values : List (DVal CoreDialect)) : Option (HVector toType types) :=
  if h : values.map (·.1) = types then some (h ▸ asmVector values) else none

theorem asmVector?_values (types : List Ty) (values : List (DVal CoreDialect))
    {vs : HVector toType types} (h : asmVector? types values = some vs) : vs.toDVals = values := by
  unfold asmVector? at h
  split at h
  · rename_i eq; subst types; cases h; exact asmVector_values _
  · cases h

variable {N W A : Type} [DecidableEq N] {w : N → Nat}

/-- The machine responder dispatches only after it has resolved its operands.
The cursor and recorded acts come directly from the dynamic responder. -/
def consumeTypedAsm (μ : Nat → N) (inject : Act AsmRequest AsmTraceAnswer → A)
    (read : List Ty → W → Except String AsmTraceAnswer) (oracle : AsmOracle N)
    (b : AsmBlock) (ts rs : List Ty) (args : HVector toType ts) (s : Script.State A (TraceState N w) W) :
    Except Script.Fault (HVector toType rs) × Script.State A (TraceState N w) W :=
  let (result, next) := consumeAsm μ inject read oracle b rs args.toDVals s
  (result.bind (fun vs => (asmVector? rs vs).elim (.error (.misfit "assembly result has the wrong types")) .ok), next)

theorem consumeTypedAsm_cursor (μ : Nat → N) (inject : Act AsmRequest AsmTraceAnswer → A)
    (read : List Ty → W → Except String AsmTraceAnswer) (oracle : AsmOracle N)
    (b : AsmBlock) (ts rs : List Ty) (args : HVector toType ts) (s : Script.State A (TraceState N w) W) :
    AsmCursorStep inject s (consumeTypedAsm μ inject read oracle b ts rs args s).2 :=
  consumeAsm_cursor μ inject read oracle b rs args.toDVals s

theorem consumeTypedAsm_sound {ε} (μ : Nat → N) (inject : Act AsmRequest AsmTraceAnswer → A)
    (read : List Ty → W → Except String AsmTraceAnswer) (oracle : AsmOracle N)
    (fits : W → A → Prop) (b : AsmBlock) (ts rs : List Ty) (args : HVector toType ts)
    (readsAct : ∀ word (event : AsmRequest) answer, read event.results word = .ok answer → fits word (inject ⟨event, answer⟩)) :
    Script.Sound (ε := ε) (σ := TraceState N w) fits
      (ExceptT.mk fun s => .pure (consumeTypedAsm μ inject read oracle b ts rs args s))
      (TraceM.mapActs (fun a => [inject a]) (typedAsm μ oracle b ts rs args)) := by
  intro s result out path
  simp only [ExceptT.run_mk, ChoiceTree.toSet, Ev.ok.injEq, consumeTypedAsm] at path
  cases hd : consumeAsm μ inject read oracle b rs args.toDVals s with
  | mk res st =>
    have sound := consumeAsm_sound (ε := ε) μ inject read oracle fits b rs args.toDVals readsAct s res st
      (by simp [ExceptT.run_mk, ChoiceTree.toSet, hd])
    rw [hd] at path
    cases res with
    | error err =>
      cases path
      cases err with
      | misfit msg => trivial
      | ub r =>
        obtain ⟨tr, records, raw, admit, equiv⟩ := sound
        cases raw with
        | error p =>
          obtain ⟨reason, acts⟩ := p
          cases equiv
          exact ⟨_, records, .error (r, acts), admit, rfl⟩
        | ok p => cases equiv
    | ok vs =>
      cases hv : asmVector? rs vs with
      | none => simp [hv, Except.bind] at path; obtain ⟨rfl, rfl⟩ := path; trivial
      | some vec =>
        simp [hv, Except.bind] at path
        obtain ⟨rfl, rfl⟩ := path
        obtain ⟨tr, records, raw, admit, equiv⟩ := sound
        cases raw with
        | error p => cases equiv
        | ok p =>
          obtain ⟨rawVs, acts, after⟩ := p
          cases equiv
          refine ⟨_, records, .ok (vec, acts, out.state), ?_, rfl⟩
          change traceAsm μ oracle b rs args.toDVals s.state (.ok (vec.toDVals, acts, out.state))
          rwa [asmVector?_values rs vs hv]

end Koan.Core
