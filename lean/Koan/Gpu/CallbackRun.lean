import Koan.Execution.CallbackScript
import Koan.Gpu.ScriptedSound

/-!
# Core and GPU programs running module callbacks

A world may request a typed module callback in any pending declaration,
including from inside another callback. The scripted and relational runs
share the same function evaluator and their individual response steps.
-/

namespace Koan.Gpu.Callback

open Memory

variable [WorkItem] {W : Type} {N : Type} [DecidableEq N]
  (lay : N → MemLayout) (names : DialectEffects.Mem CoreGpu → N) (items : RunItems)

abbrev Phases [WorkItem] :=
  CallbackWorld.Phases CoreGpu (DialectTrace.Event CoreGpu) (DialectTrace.Answer CoreGpu)

abbrev Scripted {W N : Type} [WorkItem] (unit : N → Nat) := Script.M Phases (TraceState N unit) W Core.Op

def surface : CallbackWorld.Surface CoreGpu (DialectTrace.Event CoreGpu) (DialectTrace.Answer CoreGpu) where
  call g vs seen := .inl (.call g (vs.map coreVal) seen)
  answer r := .inl (r.values.map coreVal, r.actions)

/-- An actual dialect event is kept intact inside its enclosing callback. -/
def ordinary (act : ScriptActs) : List Phases := [⟨.inl act.event, .inl act.answer⟩]

@[instance_reducible] def tracedDenote : DialectDenote CoreGpu (TraceM Phases (TraceState N (unitsOf lay))) :=
  let ops := DialectTrace.traceAt (d := CoreGpu) lay names items
  { denote := fun o args => TraceM.mapActs ordinary (ops.denote o args)
    exit := fun o args => TraceM.mapActs ordinary (ops.exit o args)
    pick := fun o good args => TraceM.mapActs ordinary (ops.pick o good args) }

@[instance_reducible] def scriptDenote : DialectDenote CoreGpu (Scripted (W := W) (unitsOf lay)) :=
  let mem := memTreeDenote lay names items
  { denote := fun o args => Script.liftMem (mem.denote o args)
    exit := fun o args => Script.liftMem (mem.exit o args)
    pick := fun o good args => Script.liftMem (mem.pick o good args) }

theorem opRules (fits : W → Phases → Prop) :
    letI := tracedDenote lay names items
    letI := scriptDenote (W := W) lay names items
    Script.Sound.OpRules (d := CoreGpu) (ε := Core.Op) (w := unitsOf lay) fits := by
  letI := tracedDenote lay names items
  letI := scriptDenote (W := W) lay names items
  letI := memTreeDenote lay names items
  letI := DialectMemDenote.denoteAt (d := CoreGpu) lay names items
  have mapped := memMapsDenote lay names items
  constructor
  · intro o args
    change Script.Sound fits (Script.liftMem _) (TraceM.mapActs ordinary _)
    rw [← (opLiftsMem lay names items o args).1, TraceM.mapActs_liftMem, ← mapped.denote o args]
    exact Script.Sound.liftMem _
  · intro o args
    change Script.Sound fits (Script.liftMem _) (TraceM.mapActs ordinary _)
    rw [← (opLiftsMem lay names items o args).2.1, TraceM.mapActs_liftMem, ← mapped.exit o args]
    exact Script.Sound.liftMem _
  · intro o good args
    change Script.Sound fits (Script.liftMem _) (TraceM.mapActs ordinary _)
    rw [← (opLiftsMem lay names items o args).2.2 good, TraceM.mapActs_liftMem, ← mapped.pick o good args]
    exact Script.Sound.liftMem _

variable (reader : CallbackWorld.Reader CoreGpu W) (access : CallbackWorld.Permissions CoreGpu)

/-- Every returned, exhausted, stuck or UB path of the callback-aware
script follows a relational world invoking the same functions on the same
typed values and retaining every phase of its nested trace. -/
theorem run_sound (mod : Module CoreGpu) (f : Func CoreGpu)
    (args : HVector toType (f.params.map (·.2))) (fuel : Nat) :
    letI := tracedDenote lay names items
    letI := scriptDenote (W := W) lay names items
    let sx := CallbackWorld.scripted (ε := Core.Op) (w := unitsOf lay) reader surface access (fun n => names (.inl n))
    let tx := CallbackWorld.respond (w := unitsOf lay) surface access (fun n => names (.inl n))
    Script.Sound.ExceptPath (reader.Fits surface)
      (f.run (interaction := .ofResponses sx) mod args fuel)
      (f.run (interaction := .ofResponses tx) mod args fuel) := by
  letI := tracedDenote lay names items
  letI := scriptDenote (W := W) lay names items
  exact Script.Sound.runRespond (opRules lay names items _) _ _
    (fun m g ts rs phase => CallbackWorld.scripted_sound reader surface access _ m g ts rs phase) mod f args fuel

/-- The executable semantics follows the supplied script at every actual
external call, re-entering this very function interpreter for a callback. -/
def worldTree (reader : CallbackWorld.Reader CoreGpu W) (access : CallbackWorld.Permissions CoreGpu)
    (mod : Module CoreGpu) (f : Func CoreGpu) (args : HVector toType (f.params.map (·.2)))
    (fuel : Nat) (script : List W) : ChoiceTree Core.Op (WorldPath Phases (RunEnd mod)) :=
  letI := scriptDenote (W := W) mod.layout.entry memName mod.runItems
  let response := CallbackWorld.scripted (ε := Core.Op) (w := unitsOf mod.layout.entry) reader surface access id
  let initial : Script.State Phases (TraceState Nat (unitsOf mod.layout.entry)) W :=
    ⟨TraceState.init (RunItems.start CoreGpu mod.layout.entry memName mod.runItems), script, []⟩
  worldEnd mod script.length <$> (f.run (interaction := .ofResponses response) mod args fuel).run.run initial

end Koan.Gpu.Callback
