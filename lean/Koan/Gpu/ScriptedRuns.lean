import Koan.Core.ScriptCall
import Koan.Execution.ScriptTreeRuns
import Koan.Gpu.EndModes
import Koan.Gpu.ScriptedVolatile

/-!
# Core and GPU runs at a scripted world

The dialect sum takes one typed answer at a declaration and uses its
ordinary rules on the current memories for other operations. A completed
path reports the observed end and every act it consumed.
-/

namespace Koan.Gpu

variable [WorkItem] {W : Type} {N : Type} [DecidableEq N]
  (lay : N → MemLayout) (names : DialectEffects.Mem CoreGpu → N) (items : RunItems)

/-- Run one external declaration against the next answer. Resolve handles in
the state after its writes and heap actions. Each successful path records
exactly the act that the core's installed external-call rule admits. -/
def consumeCall (read : ReadAnswer W) (g : Name) (args : List (DVal CoreGpu)) (rs : List CoreGpu.Ty) :
    Script.State ScriptActs (TraceState N (unitsOf lay)) W →
      Except Script.Fault (List (DVal CoreGpu)) × Script.State ScriptActs (TraceState N (unitsOf lay)) W := fun s =>
  match s.remaining with
  | [] => (.error (.misfit s!"there is no answer for the call to @{g}"), s)
  | word :: words =>
    match read (rs.map coreTy) word with
    | .error msg => (.error (.misfit s!"in the answer for @{g}: {msg}"), s)
    | .ok (reply, actions) =>
      match Core.answerCall (fun n => names (.inl n)) g (args.map coreVal) (rs.map coreTy) reply actions s.state with
      | none => (.error (.misfit s!"@{g}'s answer uses an unavailable handle or memory action"), s)
      | some (vs, act, after) => (.ok (vs.map (Dialect.sum.DVal.toSum (e := GpuExt))),
          ⟨after, words, Act.inl act :: s.revActs⟩)

/-- The declaration rule in the scripted monad uses the deterministic
response step, keeping each path's remaining answers and history. -/
def scriptCall (read : ReadAnswer W) (g : Name) (args : List (DVal CoreGpu)) (rs : List CoreGpu.Ty) :
    Scripted (W := W) (unitsOf lay) (List (DVal CoreGpu)) :=
  ExceptT.mk fun s => .pure (consumeCall lay names read g args rs s)

/-- The concrete accepted answer gives one of the sum's external-call paths
with identical event, actions, results and escaped memories. -/
theorem scriptCall_sound (read : ReadAnswer W) (g : Name) (args : List (DVal CoreGpu)) (rs : List CoreGpu.Ty) :
    letI := DialectTrace.traceAt (d := CoreGpu) lay names items
    Script.Sound (AnswerFits read) (scriptCall lay names read g args rs)
      (DialectExtCall.extCall (d := CoreGpu) g args rs) := by
  letI := DialectTrace.traceAt (d := CoreGpu) lay names items
  intro s res out h
  simp only [scriptCall, consumeCall, ExceptT.run_mk, ChoiceTree.toSet, Ev.ok.injEq] at h
  split at h
  · cases h; trivial
  · rename_i word words hremaining
    split at h
    · cases h; trivial
    · split at h
      · cases h; trivial
      · rename_i vs act after ha
        cases h
        have answer := Core.answerCall_reply _ ha
        refine ⟨[Act.inl act], ⟨rfl, hremaining ▸ .cons ?_ (.nil _)⟩, (extCall_iff lay names items ..).2 ⟨vs, act, after, ?_, rfl⟩⟩
        · unfold AnswerFits
          simp only [Act.inl, answer.1, answer.2]
          assumption
        · exact (Core.traceExtCall_iff_answerCall _).2 ⟨_, _, vs, act, after, ha, rfl⟩

/-- The sum's ordinary operation rules in the scripted tree. Their memory
semantics receives the memories of the current path, including every update
made by earlier calls. -/
@[instance_reducible] def scriptDenote (read : ReadAnswer W) : DialectDenote CoreGpu (Scripted (W := W) (unitsOf lay)) :=
  let mem := memTreeDenote lay names items
  { denote := fun o args => if h : opVolatile o then
        ExceptT.mk fun s => .pure (consumeVolatile lay names read o h args s)
      else Script.liftMem (mem.denote o args)
    exit := fun o args => Script.liftMem (mem.exit o args)
    pick := fun o good args => Script.liftMem (mem.pick o good args)
    resultSlot := fun as t => Script.liftMem (mem.resultSlot as t)
    enterArg := fun as t x => Script.liftMem (mem.enterArg as t x)
    leaveResult := fun as t slot x => Script.liftMem (mem.leaveResult as t slot x) }

/-- The scripted rules do the default at the places of a signature, as the
rules over the tree do. -/
instance scriptHooks (read : ReadAnswer W) :
    @HooksDefault CoreGpu _ _ (Scripted (W := W) (unitsOf lay)) _ (scriptDenote lay names items read) :=
  letI := memTreeDenote lay names items
  letI := scriptDenote lay names items read
  ⟨fun as t => (congrArg Script.liftMem ((memTreeHooks lay names items).resultSlot as t)).trans
      (Script.liftMem_pure _),
    fun as t x => (congrArg Script.liftMem ((memTreeHooks lay names items).enterArg as t x)).trans
      (Script.liftMem_pure _),
    fun as t s x =>
      (congrArg Script.liftMem ((memTreeHooks lay names items).leaveResult as t s x)).trans
        (Script.liftMem_pure _)⟩

/-- The real executable rules supply every hypothesis of the generic
function simulation, including declarations and indirect calls. -/
theorem scriptRules (read : ReadAnswer W) :
    letI := DialectTrace.traceAt (d := CoreGpu) lay names items
    letI := scriptDenote lay names items read
    letI : DialectExtCall CoreGpu (Scripted (W := W) (unitsOf lay)) := ⟨scriptCall lay names read⟩
    Script.Sound.Rules (d := CoreGpu) (A := ScriptActs) (N := N) (W := W) (ε := Core.Op) (w := unitsOf lay) (AnswerFits read) := by
  letI := DialectTrace.traceAt (d := CoreGpu) lay names items
  letI := scriptDenote lay names items read
  letI : DialectExtCall CoreGpu (Scripted (W := W) (unitsOf lay)) := ⟨scriptCall lay names read⟩
  letI := memTreeDenote lay names items
  letI := ordinaryMemory.denoteAt lay names items
  have mapped := ordinary_memMapsDenote lay names items
  refine ⟨?_, scriptCall_sound lay names items read⟩
  constructor
  · intro o args
    by_cases h : opVolatile o = true
    · change Script.Sound _ (dite (opVolatile o = true) _ _) _
      rw [dite_eq_left h]
      exact consumeVolatile_sound lay names items read o h args
    · have ordinary := Bool.eq_false_iff.mpr h
      change Script.Sound _ (dite (opVolatile o = true) _ _) _
      rw [dite_eq_right h, ← (opLiftsMem lay names items o ordinary args).1, ← mapped.denote o args]
      exact Script.Sound.liftMem _
  · intro o args
    rw [← (opExitPickLift lay names items o args).1, ← mapped.exit o args]
    exact Script.Sound.liftMem _
  · intro o good args
    rw [← (opExitPickLift lay names items o args).2 good, ← mapped.pick o good args]
    exact Script.Sound.liftMem _
  · exact Script.Sound.hooks_of_default (scriptHooks lay names items read)
      (TraceHooksDefault.traceAt lay names items)

end Koan.Gpu

namespace Koan.Gpu

open Memory

variable [WorkItem] {W : Type}

/-- The path and trace at a finite budget, or the user's script diagnosis
when the path cannot consume exactly its answers. -/
inductive WorldPath (A R : Type) where
  | done (path : Except Stuck (Outcome R)) (trace : List A)
  | misfit (reason : String)

/-- The scripted tree's stateful result as an observable path. Every branch
gets its own script cursor. An incomplete path reports its actual prefix. -/
def worldEndParts {A : Type} (mod : Module CoreGpu) (total : Nat) (remaining : List W) (revActs : List A)
    (escaped : List (Nat × AllocId)) (result : Except Script.Fault (Except Stuck
      (Result (List (DVal CoreGpu) × Memories Nat (unitsOf mod.layout.entry))))) :
    WorldPath A (RunEnd mod) :=
  let tr := revActs.reverse
  match result with
  | .error (.misfit msg) => .misfit msg
  | _ =>
    if !remaining.isEmpty then
      let shown := if tr.isEmpty then "no response" else if tr.length == 1 then "1 response" else s!"{tr.length} responses"
      .misfit s!"the run takes {shown}, and the script answers {total}"
    else match result with
      | .error (.ub r) => .done (.ok (.ub r)) tr
      | .error (.misfit msg) => .misfit msg
      | .ok (.error e) => .done (.error e) tr
      | .ok (.ok .fuelExhausted) => .done (.ok .fuelExhausted) tr
      | .ok (.ok (.ret (vs, mem))) =>
        .done (.ok (.ret ⟨vs, mem, escaped, mod.runItems.globalRoots CoreGpu memName⟩)) tr

/-- Observe the stateful interpreter at its final cursor. -/
def worldEnd {A : Type} (mod : Module CoreGpu) (total : Nat)
    (r : Except Script.Fault (Except Stuck (Result (List (DVal CoreGpu)))) ×
      Script.State A (TraceState Nat (unitsOf mod.layout.entry)) W) :
    WorldPath A (RunEnd mod) :=
  worldEndParts mod total r.2.remaining r.2.revActs r.2.state.escaped (Script.packResult r.2.state.mem r.1)

/-- The bounded interpreter at a scripted world, with the module's actual
start memories, frame discipline, work item and function table. -/
def worldTree (read : ReadAnswer W) (mod : Module CoreGpu) (f : Func CoreGpu)
    (args : HVector toType (f.params.map (·.2))) (fuel : Nat) (script : List W) :
    ChoiceTree Core.Op (WorldPath ScriptActs (RunEnd mod)) :=
  letI := scriptDenote mod.layout.entry memName mod.runItems read
  letI : DialectExtCall CoreGpu (Scripted (W := W) (unitsOf mod.layout.entry)) :=
    ⟨scriptCall mod.layout.entry memName read⟩
  let initial : Script.State ScriptActs (TraceState Nat (unitsOf mod.layout.entry)) W :=
    ⟨TraceState.init (RunItems.start CoreGpu mod.layout.entry memName mod.runItems), script, []⟩
  worldEnd mod script.length <$> (f.run (m := Scripted (W := W) _) mod args fuel).run.run initial

end Koan.Gpu
