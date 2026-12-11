import Koan.Gpu.AsmRuns
import Koan.Gpu.ScriptedAsm
import Koan.Gpu.ScriptedSound

/-!
# Assembly in the scripted world of a core and GPU run

The scripted world with assembly answers external calls and observable
assembly from one ordered script, and unobservable assembly from the
world's keyed rows. The acts are those of `Core.AsmMachine`: a call's act
returns, and an assembly act either returns or reports the fault its block
declares. Every path of the scripted tree is a path of `Gpu.asmRunAt` at the
world's oracle, with the same trace, and consumes the whole script.

`koan-ref run --world` runs the callback world with assembly instead
(`Gpu.AsmCallback.worldTree`), which reads assembly answers with this
file's `ReadAsm` and records calls with `callAct`. `worldAsmTree` stays: it
is the scripted world whose paths `worldAsmTree_admitted` relates to
`Gpu.asmRunAt`, the spec's run with assembly, and the callback runs do not
restate that relation.
-/

namespace Koan.Gpu

open Memory

variable [WorkItem] {W : Type} {N : Type} [DecidableEq N]
  (lay : N → MemLayout) (names : DialectEffects.Mem CoreGpu → N) (items : RunItems)

abbrev AsmActs := Act Core.Event Core.AsmTraceAnswer

abbrev AsmScripted {N W : Type} (unit : N → Nat) := Script.M AsmActs (TraceState N unit) W Core.Op

/-- An external call's act among the acts of assembly: it returns. -/
def callAct [WorkItem] : ScriptActs → List AsmActs
  | ⟨.inl event, .inl answer⟩ => [⟨event, .returned answer⟩]
  | _ => []

def assemblyAct (a : Act Core.AsmRequest Core.AsmTraceAnswer) : AsmActs := ⟨.asm a.event, a.answer⟩

/-- The CLI reads an ordered answer to assembly at its declared result types. -/
abbrev ReadAsm (W : Type) := List Core.Ty → W → Except String Core.AsmTraceAnswer

/-- A script line answers an act when it is the call's answer, or when it
reads as this assembly response at the request's result types. -/
def AsmFits (read : ReadAnswer W) (readAsm : ReadAsm W) (word : W) (act : AsmActs) : Prop :=
  (∃ a, AnswerFits read word a ∧ callAct a = [act]) ∨
    ∃ event answer, readAsm event.results word = .ok answer ∧ act = assemblyAct ⟨event, answer⟩

/-- A call consumes its answer by `consumeCall` and records its act. -/
def consumeAsmCall (read : ReadAnswer W) (g : Name) (args : List (DVal CoreGpu)) (rs : List CoreGpu.Ty)
    (s : Script.State AsmActs (TraceState N (unitsOf lay)) W) :
    Except Script.Fault (List (DVal CoreGpu)) × Script.State AsmActs (TraceState N (unitsOf lay)) W :=
  let (r, t) := consumeCall lay names read g args rs ⟨s.state, s.remaining, []⟩
  (r, ⟨t.state, t.remaining, (t.revActs.reverse.flatMap callAct).reverse ++ s.revActs⟩)

def asmScriptCall (read : ReadAnswer W) (g : Name) (args : List (DVal CoreGpu)) (rs : List CoreGpu.Ty) :
    AsmScripted (W := W) (unitsOf lay) (List (DVal CoreGpu)) :=
  ExceptT.mk fun s => .pure (consumeAsmCall lay names read g args rs s)

/-- The traced external call, its acts among those of assembly. -/
def asmTraceCall (g : Name) (args : List (DVal CoreGpu)) (rs : List CoreGpu.Ty) :
    Core.AsmMachine N (unitsOf lay) (List (DVal CoreGpu)) :=
  letI := DialectTrace.traceAt (d := CoreGpu) lay names items
  TraceM.mapActs callAct (DialectExtCall.extCall (d := CoreGpu) g args rs)

omit [DecidableEq N] in
theorem consumes_callAct {read : ReadAnswer W} {readAsm : ReadAsm W} :
    ∀ {before trace after}, Script.Consumes (AnswerFits read) before trace after →
      Script.Consumes (AsmFits read readAsm) before (trace.flatMap callAct) after
  | _, _, _, .nil rest => .nil rest
  | _, _, _, .cons (act := ⟨event, answer⟩) head tail => by
    cases answer with
    | inr _ => exact head.elim
    | inl answer =>
      cases event with
      | inr e => exact (e : Empty).elim
      | inl event => exact .cons (.inl ⟨_, head, rfl⟩) (consumes_callAct tail)

/-- A call answered by the script is a path of the traced call. -/
theorem asmScriptCall_sound (read : ReadAnswer W) (readAsm : ReadAsm W) (g : Name)
    (args : List (DVal CoreGpu)) (rs : List CoreGpu.Ty) :
    Script.Sound (AsmFits read readAsm) (asmScriptCall lay names read g args rs)
      (asmTraceCall lay names items g args rs) := by
  intro s res out h
  cases hc : consumeCall lay names read g args rs ⟨s.state, s.remaining, []⟩ with
  | mk r t =>
    simp only [asmScriptCall, consumeAsmCall, hc, ExceptT.run_mk, ChoiceTree.toSet, Ev.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨hr, hout⟩ := h
    subst hr hout
    have base := scriptCall_sound lay names items read g args rs ⟨s.state, s.remaining, []⟩ res t
      (by simp [scriptCall, ExceptT.run_mk, ChoiceTree.toSet, hc])
    have lift : ∀ {tr : List ScriptActs}, Script.Records (AnswerFits read) ⟨s.state, s.remaining, []⟩ tr t →
        Script.Records (AsmFits read readAsm) s (tr.flatMap callAct)
          ⟨t.state, t.remaining, (t.revActs.reverse.flatMap callAct).reverse ++ s.revActs⟩ := by
      intro tr rec
      refine ⟨?_, consumes_callAct rec.consumed⟩
      simp [rec.revActs]
    cases res with
    | ok a =>
      obtain ⟨tr, rec, hy⟩ := base
      exact ⟨_, lift rec, _, hy, rfl⟩
    | error e =>
      cases e with
      | misfit _ => trivial
      | ub reason =>
        obtain ⟨tr, rec, hy⟩ := base
        exact ⟨_, lift rec, _, hy, rfl⟩

/-- The scripted rules: assembly answers from the world, and every other op
runs by its rule with memory on the path's memories. -/
@[instance_reducible] def asmScriptDenote (readAsm : ReadAsm W) (oracle : Core.AsmOracle N) :
    DialectDenote CoreGpu (AsmScripted (W := W) (unitsOf lay)) :=
  let mem := memTreeDenote lay names items
  { denote := fun o args => if h : opAssembly o = true then
        ExceptT.mk fun s => .pure (consumeAssembly (fun n => names (.inl n)) assemblyAct readAsm oracle o h args s)
      else Script.liftMem (mem.denote o args)
    exit := fun o args => Script.liftMem (mem.exit o args)
    pick := fun o good args => Script.liftMem (mem.pick o good args)
    resultSlot := fun as t => Script.liftMem (mem.resultSlot as t)
    enterArg := fun as t x => Script.liftMem (mem.enterArg as t x)
    leaveResult := fun as t slot x => Script.liftMem (mem.leaveResult as t slot x) }

/-- The scripted rules with assembly do the default at the places of a
signature, as the path's memory rules do. -/
instance asmScriptHooks (readAsm : ReadAsm W) (oracle : Core.AsmOracle N) :
    @HooksDefault CoreGpu _ _ (AsmScripted (W := W) (unitsOf lay)) _
      (asmScriptDenote lay names items readAsm oracle) :=
  letI := memTreeDenote lay names items
  letI := asmScriptDenote lay names items readAsm oracle
  ⟨fun as t => (congrArg Script.liftMem ((memTreeHooks lay names items).resultSlot as t)).trans
      (Script.liftMem_pure _),
    fun as t x => (congrArg Script.liftMem ((memTreeHooks lay names items).enterArg as t x)).trans
      (Script.liftMem_pure _),
    fun as t s x =>
      (congrArg Script.liftMem ((memTreeHooks lay names items).leaveResult as t s x)).trans
        (Script.liftMem_pure _)⟩

/-- The traced semantics of a run at a world: `Gpu.asmRunAt` at the
world's oracle, with the world's external calls. -/
@[instance_reducible] def asmWorldRun (oracle : Core.AsmOracle N) :
    DialectRun CoreGpu (Core.AsmMachine N (unitsOf lay)) :=
  asmRunAt lay names items oracle (asmTraceCall lay names items)

theorem asmWorldRun_assembly (oracle : Core.AsmOracle N) (o : CoreGpu.Op) (h : opAssembly o = true)
    (args : HVector toType (sig o)) :
    (asmWorldRun lay names items oracle).denote o args =
      tracedAssembly (fun n => names (.inl n)) assemblyAct oracle o h args := by
  cases o with
  | inl o => cases o <;> first | rfl | cases h
  | inr o => cases h

theorem asmWorldRun_ordinary (oracle : Core.AsmOracle N) (o : CoreGpu.Op) (h : opAssembly o = false)
    (args : HVector toType (sig o)) :
    (asmWorldRun lay names items oracle).denote o args =
      TraceM.liftMem ((ordinaryMemory.denoteAt lay names items).denote o args) := by
  cases o with
  | inl o => cases o <;> first | rfl | cases h
  | inr o => rfl

theorem asmWorldRun_exit (oracle : Core.AsmOracle N) (o : CoreGpu.Op) (args : HVector toType (sig o)) :
    (asmWorldRun lay names items oracle).exit o args =
      TraceM.liftMem ((ordinaryMemory.denoteAt lay names items).exit o args) := by
  cases o with
  | inl o => cases o <;> rfl
  | inr o => rfl

theorem asmWorldRun_pick (oracle : Core.AsmOracle N) (o : CoreGpu.Op) (good) (args : HVector toType (sig o)) :
    (asmWorldRun lay names items oracle).pick o good args =
      TraceM.liftMem ((ordinaryMemory.denoteAt lay names items).pick o good args) := by
  cases o with
  | inl o => cases o <;> rfl
  | inr o => rfl

/-- Every scripted rule follows its traced rule, assembly included. -/
theorem asmScriptRules (read : ReadAnswer W) (readAsm : ReadAsm W) (oracle : Core.AsmOracle N) :
    letI := (asmWorldRun lay names items oracle).toDialectDenote
    letI := (asmWorldRun lay names items oracle).toDialectExtCall
    letI := asmScriptDenote lay names items readAsm oracle
    letI : DialectExtCall CoreGpu (AsmScripted (W := W) (unitsOf lay)) := ⟨asmScriptCall lay names read⟩
    Script.Sound.Rules (d := CoreGpu) (A := AsmActs) (N := N) (W := W) (ε := Core.Op) (w := unitsOf lay)
      (AsmFits read readAsm) := by
  letI := (asmWorldRun lay names items oracle).toDialectDenote
  letI := (asmWorldRun lay names items oracle).toDialectExtCall
  letI := asmScriptDenote lay names items readAsm oracle
  letI : DialectExtCall CoreGpu (AsmScripted (W := W) (unitsOf lay)) := ⟨asmScriptCall lay names read⟩
  letI := memTreeDenote lay names items
  letI := ordinaryMemory.denoteAt lay names items
  have mapped := ordinary_memMapsDenote lay names items
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro o args
    by_cases h : opAssembly o = true
    · change Script.Sound _ (dite (opAssembly o = true) _ _) _
      rw [dite_eq_left h]
      change Script.Sound _ _ ((asmWorldRun lay names items oracle).denote o args)
      rw [asmWorldRun_assembly lay names items oracle o h args]
      exact consumeAssembly_sound _ _ _ _ _ o h args fun _ event answer ok => .inr ⟨event, answer, ok, rfl⟩
    · have ordinary := Bool.eq_false_iff.mpr h
      change Script.Sound _ (dite (opAssembly o = true) _ _) _
      rw [dite_eq_right h]
      change Script.Sound _ _ ((asmWorldRun lay names items oracle).denote o args)
      rw [asmWorldRun_ordinary lay names items oracle o ordinary args, ← mapped.denote o args]
      exact Script.Sound.liftMem _
  · intro o args
    change Script.Sound _ _ ((asmWorldRun lay names items oracle).exit o args)
    rw [asmWorldRun_exit, ← mapped.exit o args]
    exact Script.Sound.liftMem _
  · intro o good args
    change Script.Sound _ _ ((asmWorldRun lay names items oracle).pick o good args)
    rw [asmWorldRun_pick, ← mapped.pick o good args]
    exact Script.Sound.liftMem _
  · refine ⟨fun as t => ?_, fun as t x => ?_, fun as t s x => ?_⟩
    · change Script.Sound _ (Script.liftMem _)
        (TraceM.liftMem ((ordinaryMemory.denoteAt lay names items).resultSlot as t))
      rw [← mapped.resultSlot as t]
      exact Script.Sound.liftMem _
    · change Script.Sound _ (Script.liftMem _)
        (TraceM.liftMem ((ordinaryMemory.denoteAt lay names items).enterArg as t x))
      rw [← mapped.enterArg as t x]
      exact Script.Sound.liftMem _
    · change Script.Sound _ (Script.liftMem _)
        (TraceM.liftMem ((ordinaryMemory.denoteAt lay names items).leaveResult as t s x))
      rw [← mapped.leaveResult as t s x]
      exact Script.Sound.liftMem _
  · exact asmScriptCall_sound lay names items read readAsm

/-- The bounded interpreter at a world with assembly, from the module's
start memories, with one keyed oracle for the whole run. -/
def worldAsmTree (read : ReadAnswer W) (readAsm : ReadAsm W) (oracle : Core.AsmOracle Nat)
    (mod : Module CoreGpu) (f : Func CoreGpu) (args : HVector toType (f.params.map (·.2)))
    (fuel : Nat) (script : List W) : ChoiceTree Core.Op (WorldPath AsmActs (RunEnd mod)) :=
  letI := asmScriptDenote (W := W) mod.layout.entry memName mod.runItems readAsm oracle
  letI : DialectExtCall CoreGpu (AsmScripted (W := W) (unitsOf mod.layout.entry)) :=
    ⟨asmScriptCall mod.layout.entry memName read⟩
  let initial : Script.State AsmActs (TraceState Nat (unitsOf mod.layout.entry)) W :=
    ⟨TraceState.init (RunItems.start CoreGpu mod.layout.entry memName mod.runItems), script, []⟩
  worldEnd mod script.length <$> (f.run (m := AsmScripted (W := W) _) mod args fuel).run.run initial

end Koan.Gpu
