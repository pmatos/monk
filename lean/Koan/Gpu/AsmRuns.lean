import Koan.Core.AsmRuns
import Koan.Gpu.Asm
import Koan.Gpu.Semantics
import Koan.Sum.EffectLaws

/-!
# Assembly runs in mixed core and GPU modules

The sum uses the real module, work-item, memory layout and symbol table.
A single oracle surrounds every call frame. Ordinary instructions use their
existing rules and assembly suspends at its operation site. Without a world
external declarations retain their stand-in, while assembly ranges over all
its admissible responses.
-/

namespace Koan.Gpu

open Memory

variable [WorkItem] {N : Type} [DecidableEq N] (lay : N → MemLayout)
  (ρ : DialectEffects.Mem CoreGpu → N) (items : RunItems)

@[instance_reducible] def asmRunAt (oracle : Core.AsmOracle N)
    (external : Name → List (DVal CoreGpu) → List CoreGpu.Ty →
      Core.AsmMachine N (unitsOf lay) (List (DVal CoreGpu))) :
    DialectRun CoreGpu (Core.AsmMachine N (unitsOf lay)) :=
  letI := DialectMemDenote.denoteAt (d := CoreGpu) lay ρ items
  { denote op args := match assembly? op with
      | some (.block b ts rs) => HVector.toSum <$> Core.denoteAsm lay (fun n => ρ (.inl n)) oracle
          b ts rs (HVector.ofSum args)
      | none => TraceM.liftMem (DialectDenote.denote (d := CoreGpu) op args)
    exit op args := TraceM.liftMem (DialectDenote.exit (d := CoreGpu) op args)
    pick op found args := TraceM.liftMem (DialectDenote.pick (d := CoreGpu) op found args)
    resultSlot as t := TraceM.liftMem (DialectDenote.resultSlot (d := CoreGpu) as t)
    enterArg as t x := TraceM.liftMem (DialectDenote.enterArg (d := CoreGpu) as t x)
    leaveResult as t slot x :=
      TraceM.liftMem (DialectDenote.leaveResult (d := CoreGpu) as t slot x)
    extCall := external }

/-- At a given memory naming, retain every final memory and the cumulative
escapes, with one choice of keyed world for the whole run. -/
def asmMemoryRuns (mod : Module CoreGpu) (f : Func CoreGpu)
    (args : HVector toType (f.params.map (·.2))) (fuel : Nat) :
    SetM (Except Stuck (Result (List (DVal CoreGpu))) × TraceState N (unitsOf lay)) :=
  let program (oracle : Core.AsmOracle N) :=
    letI := asmRunAt lay ρ items oracle fun _ _ _ => MonadUB.ub extCallUB
    (f.run mod (m := Core.AsmMachine N (unitsOf lay)) args fuel).run
  Core.asmNoWorld program (TraceState.init (RunItems.start CoreGpu lay ρ items))

end Koan.Gpu
