import Koan.Execution.CallbackScript
import Koan.Gpu.ScriptedSound
import Koan.Gpu.ScriptedVolatile

/-!
# Core and GPU programs running module callbacks

A world may request a typed module callback in any pending declaration,
including from inside another callback. A volatile access reads its answer
from the same script. The scripted and relational runs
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

omit [WorkItem] in
theorem lift_coreVal (x : DVal CoreGpu) : Dialect.sum.DVal.toSum (e := GpuExt) (coreVal x) = x := by
  obtain ⟨(_|e),v⟩ := x
  · rfl
  · exact e.elim

/-- An answered volatile access is an ordinary phase at its own position:
inside the enclosing external call when it runs in a callback. -/
def volatileAct (a : VolatileAct) : Phases :=
  let act : ScriptActs := Act.inl a
  ⟨.inl act.event, .inl act.answer⟩

/-- A volatile access reads a plain answer at its own result types. A word
that names a callback target does not answer it. -/
def volatileRead (reader : CallbackWorld.Reader CoreGpu W) : ReadAnswer W := fun ts word =>
  match reader.target word with
  | some name => .error s!"a volatile access cannot call back @{name}"
  | none => match reader.values (ts.map Sum.inl) word with
    | .error msg => .error msg
    | .ok payload => .ok (payload.values.map coreVal, payload.actions)

omit [WorkItem] in
theorem coreVal_types (vs : List (DVal CoreGpu)) : ((vs.map coreVal).map (·.1)).map Sum.inl = vs.map (·.1) := by
  simp only [List.map_map]
  apply List.map_congr_left
  rintro ⟨(_|e), v⟩ _
  · rfl
  · exact e.elim

/-- The world's callback reader accepts the act that its own plain answer produced. -/
theorem volatileRead_fits (reader : CallbackWorld.Reader CoreGpu W) :
    ReadFits (volatileRead reader) volatileAct (reader.Fits surface) := by
  intro ts word vs actions ev hread htypes
  unfold volatileRead at hread
  split at hread
  · cases hread
  · rename_i htarget
    split at hread
    · cases hread
    · rename_i payload hvalues
      cases hread
      refine ⟨payload, ?_, ?_⟩
      · rw [← coreVal_types, htypes]; exact hvalues
      · simp only [htarget]; rfl

@[instance_reducible] def tracedDenote : DialectDenote CoreGpu (TraceM Phases (TraceState N (unitsOf lay))) :=
  let ops := DialectTrace.traceAt (d := CoreGpu) lay names items
  { denote := fun o args => TraceM.mapActs ordinary (ops.denote o args)
    exit := fun o args => TraceM.mapActs ordinary (ops.exit o args)
    pick := fun o good args => TraceM.mapActs ordinary (ops.pick o good args)
    resultSlot := fun as t => TraceM.mapActs ordinary (ops.resultSlot as t)
    enterArg := fun as t x => TraceM.mapActs ordinary (ops.enterArg as t x)
    leaveResult := fun as t slot x => TraceM.mapActs ordinary (ops.leaveResult as t slot x) }

/-- Ordinary operations follow their memory rules. A volatile access reads
its answer from the script at the same cursor as the calls around it. -/
@[instance_reducible] def scriptDenote (reader : CallbackWorld.Reader CoreGpu W) :
    DialectDenote CoreGpu (Scripted (W := W) (unitsOf lay)) :=
  let mem := memTreeDenote lay names items
  { denote := fun o args => if h : opVolatile o then
        ExceptT.mk fun s => .pure (consumeVolatileAs lay names (volatileRead reader) volatileAct o h args s)
      else Script.liftMem (mem.denote o args)
    exit := fun o args => Script.liftMem (mem.exit o args)
    pick := fun o good args => Script.liftMem (mem.pick o good args)
    resultSlot := fun as t => Script.liftMem (mem.resultSlot as t)
    enterArg := fun as t x => Script.liftMem (mem.enterArg as t x)
    leaveResult := fun as t slot x => Script.liftMem (mem.leaveResult as t slot x) }

/-- The scripted rules do the default at the places of a signature, as the
rules over the tree do. -/
instance scriptHooks (reader : CallbackWorld.Reader CoreGpu W) :
    @HooksDefault CoreGpu _ _ (Scripted (W := W) (unitsOf lay)) _
      (scriptDenote lay names items reader) :=
  letI := memTreeDenote lay names items
  letI := scriptDenote lay names items reader
  ⟨fun as t => (congrArg Script.liftMem ((memTreeHooks lay names items).resultSlot as t)).trans
      (Script.liftMem_pure _),
    fun as t x => (congrArg Script.liftMem ((memTreeHooks lay names items).enterArg as t x)).trans
      (Script.liftMem_pure _),
    fun as t s x =>
      (congrArg Script.liftMem ((memTreeHooks lay names items).leaveResult as t s x)).trans
        (Script.liftMem_pure _)⟩

theorem opRules (reader : CallbackWorld.Reader CoreGpu W) :
    letI := tracedDenote lay names items
    letI := scriptDenote lay names items reader
    Script.Sound.OpRules (d := CoreGpu) (ε := Core.Op) (w := unitsOf lay) (reader.Fits surface) := by
  letI := tracedDenote lay names items
  letI := scriptDenote lay names items reader
  letI := memTreeDenote lay names items
  letI := ordinaryMemory.denoteAt lay names items
  have mapped := ordinary_memMapsDenote lay names items
  constructor
  · intro o args
    by_cases h : opVolatile o = true
    · change Script.Sound _ (dite (opVolatile o = true) _ _) (TraceM.mapActs ordinary _)
      rw [dite_eq_left h]
      exact consumeVolatileAs_sound lay names items (volatileRead reader) volatileAct ordinary (fun _ => rfl)
        _ (volatileRead_fits reader) o h args
    · change Script.Sound _ (dite (opVolatile o = true) _ _) (TraceM.mapActs ordinary _)
      rw [dite_eq_right h, ← (opLiftsMem lay names items o (Bool.eq_false_iff.mpr h) args).1,
        TraceM.mapActs_liftMem, ← mapped.denote o args]
      exact Script.Sound.liftMem _
  · intro o args
    change Script.Sound _ (Script.liftMem _) (TraceM.mapActs ordinary _)
    rw [← (opExitPickLift lay names items o args).1, TraceM.mapActs_liftMem, ← mapped.exit o args]
    exact Script.Sound.liftMem _
  · intro o good args
    change Script.Sound _ (Script.liftMem _) (TraceM.mapActs ordinary _)
    rw [← (opExitPickLift lay names items o args).2 good, TraceM.mapActs_liftMem, ← mapped.pick o good args]
    exact Script.Sound.liftMem _
  · have ht := TraceHooksDefault.traceAt (d := CoreGpu) lay names items
    exact Script.Sound.hooks_of_default (scriptHooks lay names items reader)
        ⟨fun as t => (congrArg (TraceM.mapActs ordinary) (ht.resultSlot as t)).trans
            (TraceM.mapActs_pure _ _),
          fun as t x => (congrArg (TraceM.mapActs ordinary) (ht.enterArg as t x)).trans
            (TraceM.mapActs_pure _ _),
          fun as t s x => (congrArg (TraceM.mapActs ordinary) (ht.leaveResult as t s x)).trans
            (TraceM.mapActs_pure _ _)⟩

variable (reader : CallbackWorld.Reader CoreGpu W) (access : CallbackWorld.Permissions CoreGpu)

/-- Every returned, exhausted, stuck or UB path of the callback-aware
script follows a relational world invoking the same functions on the same
typed values and retaining every phase of its nested trace. -/
theorem run_sound (mod : Module CoreGpu) (hU : mod.Unmarked) (f : Func CoreGpu)
    (args : HVector toType (f.params.map (·.2))) (fuel : Nat) :
    letI := tracedDenote lay names items
    letI := scriptDenote lay names items reader
    let sx := CallbackWorld.scripted (ε := Core.Op) (w := unitsOf lay) reader surface access (fun n => names (.inl n))
    let tx := CallbackWorld.respond (w := unitsOf lay) surface access (fun n => names (.inl n))
    Script.Sound.ExceptPath (reader.Fits surface)
      (f.run (interaction := .ofResponses sx) mod args fuel)
      (f.run (interaction := .ofResponses tx) mod args fuel) := by
  letI := tracedDenote lay names items
  letI := scriptDenote lay names items reader
  exact Script.Sound.runRespond (opRules lay names items reader) _ _
    (fun m g ts rs phase => CallbackWorld.scripted_sound reader surface access _ m g ts rs phase) mod hU f
    args fuel

/-- The executable semantics follows the supplied script at every actual
external call and volatile access, re-entering this very function
interpreter for a callback. -/
def worldTree (reader : CallbackWorld.Reader CoreGpu W) (access : CallbackWorld.Permissions CoreGpu)
    (mod : Module CoreGpu) (f : Func CoreGpu) (args : HVector toType (f.params.map (·.2)))
    (fuel : Nat) (script : List W) : ChoiceTree Core.Op (WorldPath Phases (RunEnd mod)) :=
  letI := scriptDenote mod.layout.entry memName mod.runItems reader
  let response := CallbackWorld.scripted (ε := Core.Op) (w := unitsOf mod.layout.entry) reader surface access id
  let initial : Script.State Phases (TraceState Nat (unitsOf mod.layout.entry)) W :=
    ⟨TraceState.init (RunItems.start CoreGpu mod.layout.entry memName mod.runItems), script, []⟩
  worldEnd mod script.length <$> (f.run (interaction := .ofResponses response) mod args fuel).run.run initial

end Koan.Gpu.Callback
