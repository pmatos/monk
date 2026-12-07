import Koan.Execution.CallbackRefine
import Koan.Execution.CallbackRunsWith
import Koan.Gpu.CallbackRun
import Koan.Gpu.ScriptedAsmWorld

/-!
# Callback runs with assembly in core and GPU modules

The callback runs of a core and GPU module take their ops' traced rules
from one combined rule at a keyed assembly oracle, fixed for the whole run
and so shared by every callback body at every depth. Inline assembly runs
by its traced assembly rule at that oracle. Every other op, a volatile
access among them, runs by the traced rule of the sum, its act's answer
returned: a volatile access asks the world, not its world-free stand-in.
What a call does at a place of a signature also runs by the traced rule of
the sum, its acts' answers returned. The acts are those of
`Core.AsmMachine`, whose answers have a slot for the fault an assembly
block declares. A call to a declaration shows the core's call event, and
the world's final answer returns. The observed callback runs with assembly
are the callback runs over this rule (`Koan.Execution.CallbackRunsWith`).
-/

namespace Koan.Gpu.AsmCallback

open Memory

variable [WorkItem] {N : Type} [DecidableEq N] (lay : N → MemLayout)
  (ρ : DialectEffects.Mem CoreGpu → N) (items : RunItems)

/-- The phases of a callback trace whose acts are those of assembly runs. -/
abbrev Phases [WorkItem] := CallbackWorld.Phases CoreGpu Core.Event Core.AsmTraceAnswer

/-- A call of the callback world is the core's call event, and its final
answer returns the core values and the world's actions. -/
def surface : CallbackWorld.Surface CoreGpu Core.Event Core.AsmTraceAnswer where
  call g vs seen := .call g (vs.map coreVal) seen
  answer r := .returned (r.values.map coreVal, r.actions)

omit [WorkItem] [DecidableEq N] in
theorem surface_monotone : surface.Monotone := fun _ _ _ _ _ vs seen =>
  ⟨rfl, ExternalCall.map_refines coreVal ExternalCall.coreVal_refines vs, seen⟩

omit [WorkItem] [DecidableEq N] in
theorem answer_injective (x y : CallbackWorld.Payload CoreGpu) (h : surface.answer x = surface.answer y) : x = y := by
  obtain ⟨xs, xa⟩ := x; obtain ⟨ys, ya⟩ := y
  change (Core.AsmResponse.returned (xs.map coreVal, xa) : Core.AsmTraceAnswer) = .returned (ys.map coreVal, ya) at h
  obtain ⟨hvs, rfl⟩ := Prod.ext_iff.1 (Core.AsmResponse.returned.inj h)
  have he := congrArg (List.map (Dialect.sum.DVal.toSum (e := GpuExt))) hvs
  simp [List.map_map, Function.comp_def, Gpu.Callback.lift_coreVal] at he
  cases he; rfl

/-- The combined traced rule at the oracle: assembly by its traced rule,
each other op by the sum's traced rule with its acts' answers returned. -/
@[instance_reducible] def opsAt (oracle : Core.AsmOracle N) :
    DialectDenote CoreGpu (Core.AsmMachine N (unitsOf lay)) :=
  let traced := DialectTrace.traceAt (d := CoreGpu) lay ρ items
  { denote := fun o args => if h : opAssembly o = true then
        tracedAssembly (fun n => ρ (.inl n)) assemblyAct oracle o h args
      else TraceM.mapActs callAct (traced.denote o args)
    exit := fun o args => TraceM.mapActs callAct (traced.exit o args)
    pick := fun o good args => TraceM.mapActs callAct (traced.pick o good args)
    resultSlot := fun as t => TraceM.mapActs callAct (traced.resultSlot as t)
    enterArg := fun as t x => TraceM.mapActs callAct (traced.enterArg as t x)
    leaveResult := fun as t slot x => TraceM.mapActs callAct (traced.leaveResult as t slot x) }

omit [DecidableEq N] in
/-- An act of the core, as an act of the sum, returns its answer. -/
theorem callAct_inl (a : Act Core.Event (Core.Reply × List WorldAct)) :
    callAct (Act.inl a : ScriptActs) = [⟨a.event, .returned a.answer⟩] :=
  rfl

omit [WorkItem] [DecidableEq N] in
/-- A volatile access is not an assembly block. -/
theorem assembly_of_volatile {o : CoreGpu.Op} (h : opVolatile o = true) : opAssembly o = false := by
  cases o with
  | inl o => cases o <;> first | rfl | cases h
  | inr o => cases h

variable (oracle : Core.AsmOracle N)

theorem opsAt_assembly (o : CoreGpu.Op) (h : opAssembly o = true) (args : HVector toType (sig o)) :
    (opsAt lay ρ items oracle).denote o args =
      tracedAssembly (fun n => ρ (.inl n)) assemblyAct oracle o h args :=
  dite_eq_left h

/-- An op other than assembly runs exactly as the sum's traced rule runs
it, each act's answer returned. -/
theorem opsAt_traced (o : CoreGpu.Op) (h : opAssembly o = false) (args : HVector toType (sig o)) :
    (opsAt lay ρ items oracle).denote o args =
      TraceM.mapActs callAct ((DialectTrace.traceAt (d := CoreGpu) lay ρ items).denote o args) :=
  dite_eq_right (by simp [h])

/-- A volatile access runs by the sum's traced volatile rule. -/
theorem opsAt_volatile_traced (o : CoreGpu.Op) (h : opVolatile o = true) (args : HVector toType (sig o)) :
    (opsAt lay ρ items oracle).denote o args =
      TraceM.mapActs callAct ((DialectTrace.traceAt (d := CoreGpu) lay ρ items).denote o args) :=
  opsAt_traced lay ρ items oracle o (assembly_of_volatile h) args

/-- A volatile access checks its address and asks the world through the
core's volatile step, its answer returned. -/
theorem opsAt_volatile (o : Core.Op) (h : o.isVolatile = true) (args : HVector toType (sig (d := CoreGpu) (.inl o))) :
    (opsAt lay ρ items oracle).denote (.inl o) args =
      TraceM.mapActs (fun a => [⟨a.event, .returned a.answer⟩])
        (HVector.toSum (base := CoreDialect) (e := GpuExt) <$>
          Core.VolatileStep.run (o.volatileStep lay (fun n => ρ (.inl n)) h (HVector.ofSum args))) := by
  rw [opsAt_volatile_traced lay ρ items oracle (.inl o) h args]
  dsimp only [DialectDenote.denote, DialectTrace.traceAt, coreGpu_instDialectTrace,
    Dialect.sum.instDialectTrace, Core.instDialectTrace]
  erw [Core.Op.volatileStep?_eq lay (fun n => ρ (.inl n)) o h, TraceM.mapActs_mapActs]
  rfl

/-- An op that is neither assembly nor a volatile access runs by its
ordinary memory rule, lifted onto the memories of the traced state. -/
theorem opsAt_ordinary (o : CoreGpu.Op) (h : opAssembly o = false) (quiet : opVolatile o = false)
    (args : HVector toType (sig o)) :
    (opsAt lay ρ items oracle).denote o args =
      TraceM.liftMem ((ordinaryMemory.denoteAt lay ρ items).denote o args) := by
  rw [opsAt_traced lay ρ items oracle o h args, ← (opLiftsMem lay ρ items o quiet args).1]
  exact TraceM.mapActs_liftMem _ _

theorem opsAt_exit (o : CoreGpu.Op) (args : HVector toType (sig o)) :
    (opsAt lay ρ items oracle).exit o args =
      TraceM.liftMem ((ordinaryMemory.denoteAt lay ρ items).exit o args) := by
  change TraceM.mapActs callAct _ = _
  rw [← (opExitPickLift lay ρ items o args).1]
  exact TraceM.mapActs_liftMem _ _

theorem opsAt_pick (o : CoreGpu.Op) (good) (args : HVector toType (sig o)) :
    (opsAt lay ρ items oracle).pick o good args =
      TraceM.liftMem ((ordinaryMemory.denoteAt lay ρ items).pick o good args) := by
  change TraceM.mapActs callAct _ = _
  rw [← (opExitPickLift lay ρ items o args).2 good]
  exact TraceM.mapActs_liftMem _ _

theorem opsAt_exit_traced (o : CoreGpu.Op) (args : HVector toType (sig o)) :
    (opsAt lay ρ items oracle).exit o args =
      TraceM.mapActs callAct ((DialectTrace.traceAt (d := CoreGpu) lay ρ items).exit o args) :=
  rfl

theorem opsAt_pick_traced (o : CoreGpu.Op) (good) (args : HVector toType (sig o)) :
    (opsAt lay ρ items oracle).pick o good args =
      TraceM.mapActs callAct ((DialectTrace.traceAt (d := CoreGpu) lay ρ items).pick o good args) :=
  rfl

/-- An assembly act, as an ordinary phase of a callback trace. -/
def assemblyPhase (a : Act Core.AsmRequest Core.AsmTraceAnswer) : Phases :=
  ⟨.inl (assemblyAct a).event, .inl (assemblyAct a).answer⟩

/-- Among the callback runs' ops, an assembly block runs by the traced
assembly rule at the oracle, each act an ordinary phase. -/
theorem tracedOps_assembly (o : CoreGpu.Op) (h : opAssembly o = true) (args : HVector toType (sig o)) :
    (CallbackRunsWith.tracedOps lay (opsAt lay ρ items oracle)).denote o args =
      tracedAssembly (fun n => ρ (.inl n)) assemblyPhase oracle o h args := by
  change TraceM.mapActs CallbackRunsWith.inject ((opsAt lay ρ items oracle).denote o args) = _
  rw [opsAt_assembly lay ρ items oracle o h args]
  cases o with
  | inr o => cases h
  | inl o =>
    cases o <;> try cases h
    exact ((MonadMorphism.mapActs _ CallbackRunsWith.inject).map_map _ _).trans
      (congrArg _ (TraceM.mapActs_mapActs _ _ _))

variable (names : Nat → N) (access : CallbackWorld.Permissions CoreGpu)

/-- The observed callback runs of a core and GPU function with assembly:
the callback runs over the combined rule at the oracle, with the world's
calls and answers on `surface`. The run names the memory `x` as `ρ x`. At
an external call or callback the world's handles name the memory `n` as
`names n`; assembly and volatile accesses name it as `ρ (.inl n)`, so a
caller picks `names` to agree with `ρ`. -/
def observedRuns (μ : Nat → N) (mod : Module CoreGpu) (f : Func CoreGpu) :
    FuncTraceRuns (HVector toType (f.params.map (·.2))) Phases
      (ObservedEnd (unitsOf lay) μ (List (DVal CoreGpu))) :=
  CallbackRunsWith.observedRuns lay names (opsAt lay ρ items oracle) surface access ρ items μ mod f

end Koan.Gpu.AsmCallback
