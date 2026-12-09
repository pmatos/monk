import Koan.Execution.ScriptTreeMono
import Koan.Gpu.AsmCallbackRuns
import Koan.Gpu.CallbackRun

/-!
# One scripted world for calls, callbacks, volatile accesses and assembly

A core and GPU run with callbacks reads every answer from one ordered
script, at every callback depth. An external call or a callback request
takes the next word through the world's callback reader. A volatile access
takes the next word as a plain answer. An observable assembly block takes
the next word through the world's assembly reader, which may also read the
fault that the block declares, and an unobservable block takes its keyed
row from one oracle fixed for the whole run. The acts are the phases of
callback traces whose answers have a slot for an assembly fault
(`Gpu.AsmCallback.Phases`). Each scripted op follows the combined traced
rule at the same oracle (`Gpu.AsmCallback.opsAt`), so every returned,
exhausted, stuck or faulting path of the scripted run follows the
relational callback run, with one fitting word per visible act.
-/

namespace Koan.Gpu.AsmCallback

open Memory

variable [WorkItem] {W : Type} {N : Type} [DecidableEq N]
  (lay : N → MemLayout) (names : DialectEffects.Mem CoreGpu → N) (items : RunItems)

abbrev Scripted {W N : Type} [WorkItem] (unit : N → Nat) := Script.M Phases (TraceState N unit) W Core.Op

/-- An answered volatile access is an ordinary phase at its own position,
inside the enclosing external call when it runs in a callback. Its answer
returns. -/
def volatilePhase (a : VolatileAct) : Phases := ⟨.inl a.event, .inl (.returned a.answer)⟩

/-- The world's callback reader accepts the phase that its own plain answer
to a volatile access produced. -/
theorem volatileRead_fits (reader : CallbackWorld.Reader CoreGpu W) :
    ReadFits (Callback.volatileRead reader) volatilePhase (reader.Fits surface) := by
  intro ts word vs actions ev hread htypes
  unfold Callback.volatileRead at hread
  split at hread
  · cases hread
  · rename_i htarget
    split at hread
    · cases hread
    · rename_i payload hvalues
      cases hread
      refine ⟨payload, ?_, ?_⟩
      · rw [← Callback.coreVal_types, htypes]; exact hvalues
      · simp only [htarget]; rfl

/-- A word answers a phase when the callback reader reads it as that call's
answer, callback request or volatile answer, or when the assembly reader
reads it at the block's result types as the phase's assembly response,
a declared fault included. -/
def Fits (reader : CallbackWorld.Reader CoreGpu W) (readAsm : ReadAsm W) (word : W) (act : Phases) : Prop :=
  reader.Fits surface word act ∨
    ∃ event answer, readAsm event.results word = .ok answer ∧ act = assemblyPhase ⟨event, answer⟩

/-- The scripted rules at a keyed oracle: an assembly block answers from the
world's assembly reader or its keyed row, a volatile access reads a plain
answer through the callback reader, and every other op follows its memory
rule. All three share the same cursor. -/
@[instance_reducible] def scriptDenote (reader : CallbackWorld.Reader CoreGpu W) (readAsm : ReadAsm W)
    (oracle : Core.AsmOracle N) : DialectDenote CoreGpu (Scripted (W := W) (unitsOf lay)) :=
  let mem := memTreeDenote lay names items
  { denote := fun o args => if h : opAssembly o = true then
        ExceptT.mk fun s => .pure (consumeAssembly (fun n => names (.inl n)) assemblyPhase readAsm oracle o h args s)
      else if v : opVolatile o = true then
        ExceptT.mk fun s => .pure (consumeVolatileAs lay names (Callback.volatileRead reader) volatilePhase o v args s)
      else Script.liftMem (mem.denote o args)
    exit := fun o args => Script.liftMem (mem.exit o args)
    pick := fun o good args => Script.liftMem (mem.pick o good args)
    resultSlot := fun as t => Script.liftMem (mem.resultSlot as t)
    enterArg := fun as t x => Script.liftMem (mem.enterArg as t x)
    leaveResult := fun as t slot x => Script.liftMem (mem.leaveResult as t slot x) }

/-- The scripted rule's hooks are the defaults: no slot, and each argument
and result as it is. -/
instance scriptHooks (reader : CallbackWorld.Reader CoreGpu W) (readAsm : ReadAsm W)
    (oracle : Core.AsmOracle N) :
    @HooksDefault CoreGpu _ _ (Scripted (W := W) (unitsOf lay)) _
      (scriptDenote lay names items reader readAsm oracle) :=
  letI := memTreeDenote lay names items
  letI := scriptDenote lay names items reader readAsm oracle
  ⟨fun as t => (congrArg Script.liftMem ((memTreeHooks lay names items).resultSlot as t)).trans
      (Script.liftMem_pure _),
    fun as t x => (congrArg Script.liftMem ((memTreeHooks lay names items).enterArg as t x)).trans
      (Script.liftMem_pure _),
    fun as t s x => (congrArg Script.liftMem ((memTreeHooks lay names items).leaveResult as t s x)).trans
      (Script.liftMem_pure _)⟩

/-- Every scripted rule follows the callback runs' traced rule at the same
oracle: assembly, volatile accesses and ordinary ops. -/
theorem opRules (reader : CallbackWorld.Reader CoreGpu W) (readAsm : ReadAsm W) (oracle : Core.AsmOracle N) :
    letI := CallbackRunsWith.tracedOps lay (opsAt lay names items oracle)
    letI := scriptDenote lay names items reader readAsm oracle
    Script.Sound.OpRules (d := CoreGpu) (ε := Core.Op) (w := unitsOf lay) (Fits reader readAsm) := by
  letI := CallbackRunsWith.tracedOps lay (opsAt lay names items oracle)
  letI := scriptDenote lay names items reader readAsm oracle
  letI := memTreeDenote lay names items
  letI := ordinaryMemory.denoteAt lay names items
  have mapped := ordinary_memMapsDenote lay names items
  constructor
  · intro o args
    change Script.Sound _ (dite (opAssembly o = true) _ _)
      ((CallbackRunsWith.tracedOps lay (opsAt lay names items oracle)).denote o args)
    by_cases ha : opAssembly o = true
    · rw [dite_eq_left ha, tracedOps_assembly lay names items oracle o ha args]
      exact consumeAssembly_sound _ _ _ _ _ o ha args fun _ event answer ok => .inr ⟨event, answer, ok, rfl⟩
    · have quiet := Bool.eq_false_iff.mpr ha
      rw [dite_eq_right ha]
      change Script.Sound _ _ (TraceM.mapActs CallbackRunsWith.inject ((opsAt lay names items oracle).denote o args))
      by_cases hv : opVolatile o = true
      · rw [dite_eq_left hv, opsAt_traced lay names items oracle o quiet args, TraceM.mapActs_mapActs]
        exact consumeVolatileAs_sound lay names items (Callback.volatileRead reader) volatilePhase _ (fun _ => rfl)
          _ (fun ts word vs actions ev hread htypes => .inl (volatileRead_fits reader ts word vs actions ev hread htypes))
          o hv args
      · rw [dite_eq_right hv, opsAt_ordinary lay names items oracle o quiet (Bool.eq_false_iff.mpr hv) args,
          TraceM.mapActs_liftMem, ← mapped.denote o args]
        exact Script.Sound.liftMem _
  · intro o args
    change Script.Sound _ (Script.liftMem _)
      (TraceM.mapActs CallbackRunsWith.inject ((opsAt lay names items oracle).exit o args))
    rw [opsAt_exit, TraceM.mapActs_liftMem, ← mapped.exit o args]
    exact Script.Sound.liftMem _
  · intro o good args
    change Script.Sound _ (Script.liftMem _)
      (TraceM.mapActs CallbackRunsWith.inject ((opsAt lay names items oracle).pick o good args))
    rw [opsAt_pick, TraceM.mapActs_liftMem, ← mapped.pick o good args]
    exact Script.Sound.liftMem _
  · letI := memTreeDenote lay names items
    letI := scriptDenote lay names items reader readAsm oracle
    refine Script.Sound.hooks_of_default ?_ ?_
    · exact ⟨fun as t => (congrArg Script.liftMem ((memTreeHooks lay names items).resultSlot as t)).trans
          (Script.liftMem_pure _),
        fun as t x => (congrArg Script.liftMem ((memTreeHooks lay names items).enterArg as t x)).trans
          (Script.liftMem_pure _),
        fun as t s x => (congrArg Script.liftMem ((memTreeHooks lay names items).leaveResult as t s x)).trans
          (Script.liftMem_pure _)⟩
    · letI := DialectTrace.traceAt (d := CoreGpu) lay names items
      have ht := TraceHooksDefault.traceAt (d := CoreGpu) lay names items
      refine ⟨?_, ?_, ?_⟩
      · intro as t
        change TraceM.mapActs CallbackRunsWith.inject
          (TraceM.mapActs callAct (DialectDenote.resultSlot (d := CoreGpu)
            (m := TraceM (DialectTrace.Acts CoreGpu) (TraceState N (unitsOf lay))) as t)) = pure none
        rw [ht.resultSlot, TraceM.mapActs_pure, TraceM.mapActs_pure]
      · intro as t x
        change TraceM.mapActs CallbackRunsWith.inject
          (TraceM.mapActs callAct (DialectDenote.enterArg (d := CoreGpu)
            (m := TraceM (DialectTrace.Acts CoreGpu) (TraceState N (unitsOf lay))) as t x)) = pure x
        rw [ht.enterArg, TraceM.mapActs_pure, TraceM.mapActs_pure]
      · intro as t s x
        change TraceM.mapActs CallbackRunsWith.inject
          (TraceM.mapActs callAct (DialectDenote.leaveResult (d := CoreGpu)
            (m := TraceM (DialectTrace.Acts CoreGpu) (TraceState N (unitsOf lay))) as t s x)) = pure x
        rw [ht.leaveResult, TraceM.mapActs_pure, TraceM.mapActs_pure]

variable (reader : CallbackWorld.Reader CoreGpu W) (readAsm : ReadAsm W) (access : CallbackWorld.Permissions CoreGpu)

/-- Every returned, exhausted, stuck or faulting path of the scripted run
with callbacks and assembly follows the relational run at the same oracle,
invoking the same functions on the same typed values and keeping every
phase of its nested trace. -/
theorem run_sound (oracle : Core.AsmOracle N) (mod : Module CoreGpu) (hU : mod.Unmarked) (f : Func CoreGpu)
    (args : HVector toType (f.params.map (·.2))) (fuel : Nat) :
    letI := CallbackRunsWith.tracedOps lay (opsAt lay names items oracle)
    letI := scriptDenote lay names items reader readAsm oracle
    let sx := CallbackWorld.scripted (ε := Core.Op) (w := unitsOf lay) reader surface access (fun n => names (.inl n))
    let tx := CallbackWorld.respond (w := unitsOf lay) surface access (fun n => names (.inl n))
    Script.Sound.ExceptPath (Fits reader readAsm)
      (f.run (interaction := .ofResponses sx) mod args fuel)
      (f.run (interaction := .ofResponses tx) mod args fuel) := by
  letI := CallbackRunsWith.tracedOps lay (opsAt lay names items oracle)
  letI := scriptDenote lay names items reader readAsm oracle
  exact Script.Sound.runRespond (opRules lay names items reader readAsm oracle) _ _
    (fun m g ts rs phase => (CallbackWorld.scripted_sound reader surface access _ m g ts rs phase).mono
      fun _ _ => .inl) mod hU f args fuel

/-- The executable semantics follows the supplied script at every external
call, callback request, volatile access and observable assembly block,
re-entering this very function interpreter for a callback, with one keyed
oracle for the whole run. -/
def worldTree (oracle : Core.AsmOracle Nat) (mod : Module CoreGpu) (f : Func CoreGpu)
    (args : HVector toType (f.params.map (·.2))) (fuel : Nat) (script : List W) :
    ChoiceTree Core.Op (WorldPath Phases (RunEnd mod)) :=
  letI := scriptDenote mod.layout.entry memName mod.runItems reader readAsm oracle
  let response := CallbackWorld.scripted (ε := Core.Op) (w := unitsOf mod.layout.entry) reader surface access id
  let initial : Script.State Phases (TraceState Nat (unitsOf mod.layout.entry)) W :=
    ⟨TraceState.init (RunItems.start CoreGpu mod.layout.entry memName mod.runItems), script, []⟩
  worldEnd mod script.length <$> (f.run (interaction := .ofResponses response) mod args fuel).run.run initial

end Koan.Gpu.AsmCallback
