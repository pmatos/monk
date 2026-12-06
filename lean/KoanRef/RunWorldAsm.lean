import Koan.Gpu.ScriptedAsmSound
import KoanRef.AsmOperations
import KoanRef.RunWorld

/-!
# Running a scripted world with assembly

`koan-ref run --world` runs the generic call-frame machine with assembly
installed (`withAssembly`): an observable block takes the next ordered
line, and a block without `observable` takes its keyed row. Its compiled
tree is identical to `Gpu.worldAsmTree`, whose paths are paths of
`Gpu.asmRunAt` (`Gpu.worldAsmTree_admitted`).
-/

namespace KoanRef

open Koan Memory

/-- The CLI's scripted world tree with assembly, on the state-and-choice machine. -/
def machineWorldAsmTree [Gpu.WorkItem] {W : Type} (read : Gpu.ReadAnswer W) (readAsm : Gpu.ReadAsm W)
    (oracle : Core.AsmOracle Nat) (mod : Module CoreGpu) (f : Func CoreGpu)
    (args : HVector toType (f.params.map (·.2))) (fuel : Nat) (script : List W) :=
  letI := gpuTreeDenote mod.layout.entry Gpu.memName mod.runItems
  let initial : Machine.ScriptState Gpu.AsmActs Nat W (unitsOf mod.layout.entry) :=
    ⟨TraceState.init (gpuStart mod), script, []⟩
  machineWorldEnd mod script.length <$> Machine.scriptEntry (ε := Core.Op) mod
    (Gpu.consumeAsmCall mod.layout.entry Gpu.memName read) f args fuel initial
    (withAssembly .none (fun n => Gpu.memName (.inl n)) Gpu.assemblyAct readAsm oracle)

@[csimp] theorem worldAsmTree_eq : @Gpu.worldAsmTree = @machineWorldAsmTree := by
  funext item W read readAsm oracle mod f args fuel script
  letI := Gpu.memTreeDenote mod.layout.entry Gpu.memName mod.runItems
  letI := Gpu.asmScriptDenote (W := W) mod.layout.entry Gpu.memName mod.runItems readAsm oracle
  letI : DialectExtCall CoreGpu (Gpu.AsmScripted (W := W) (unitsOf mod.layout.entry)) :=
    ⟨Gpu.asmScriptCall mod.layout.entry Gpu.memName read⟩
  let ops := withAssembly (w := unitsOf mod.layout.entry) .none (fun n => Gpu.memName (.inl n))
    Gpu.assemblyAct readAsm oracle
  let initial : Machine.ScriptState Gpu.AsmActs Nat W (unitsOf mod.layout.entry) :=
    ⟨TraceState.init (gpuStart mod), script, []⟩
  have quiet : Machine.QuietRules (d := CoreGpu) (A := Gpu.AsmActs) (N := Nat)
      (W := W) (ε := Core.Op) (unit := unitsOf mod.layout.entry) ops.select :=
    ⟨fun o h _ => by
      change (Gpu.opAssembly o || false) = false at h
      change dite (Gpu.opAssembly o = true) _ _ = _
      rw [dite_eq_right (by simpa using h)], fun _ _ => rfl, fun _ _ _ => rfl⟩
  have agrees : ops.Agrees (ε := Core.Op) := by
    intro o h args s
    have isAsm : Gpu.opAssembly o = true := by simpa [ops, withAssembly, Machine.OpHandler.none] using h
    change (dite (Gpu.opAssembly o = true) _ _ : Gpu.AsmScripted (W := W) _ _).run s = _
    rw [dite_eq_left isAsm]
    simp only [ops, withAssembly, dite_eq_left isAsm]
    rfl
  have eq := Machine.scriptEntry_eq ops agrees quiet mod (Gpu.consumeAsmCall mod.layout.entry Gpu.memName read)
    (fun _ _ _ _ => rfl) f args fuel initial
  change Gpu.worldEnd mod script.length <$> _ = machineWorldEnd mod script.length <$> _
  rw [eq, Functor.map_map]
  rfl

/-- A fault of the tree always appears as a program path with its prefix. -/
theorem worldAsmTree_tracksUB [Gpu.WorkItem] {W : Type} (read : Gpu.ReadAnswer W) (readAsm : Gpu.ReadAsm W)
    (oracle : Core.AsmOracle Nat) (mod : Module CoreGpu) (f : Func CoreGpu)
    (args : HVector toType (f.params.map (·.2))) (fuel : Nat) (script : List W) (reason : String) :
    ¬ (Gpu.worldAsmTree read readAsm oracle mod f args fuel script).toSet (.ub reason) := by
  rw [worldAsmTree_eq]
  letI := gpuTreeDenote mod.layout.entry Gpu.memName mod.runItems
  unfold machineWorldAsmTree
  change ¬ (ChoiceTree.bind _ _).toSet _
  rw [ChoiceTree.toSet_bind]
  rintro (⟨_, _, h⟩ | ⟨r, hr, h⟩)
  · cases h
  · exact Machine.scriptEntry_tracksUB _ _ _ _ _ _ r _ hr

/-- One observed event and its answer: a returning answer as a call's, or
the fault of an assembly block. -/
def asmActJson [Gpu.WorkItem] (a : Gpu.AsmActs) : String :=
  let answer := match a.answer with
    | .returned pair => worldAnswerJson (.inl pair)
    | .ub reason => jsonObject [("ub", jsonString reason)]
  jsonObject [("event", worldEventJson (.inl a.event)), ("answer", answer)]

/-- Format a scripted path in the established run schema. An ill-fitting
script is an argument error in every choice mode. -/
def worldLeafFields [Gpu.WorkItem] (mod : Module CoreGpu) (name : String) :
    LeafFields (ChoiceTree.Leaf Core.Op (Gpu.WorldPath Gpu.AsmActs (Gpu.RunEnd mod)))
  | .noOutcome op => .error (noRules name op)
  | .ub r => (endFields (M := mod) "[]" (.outcome (.ub r))).mapError (noRules name)
  | .ok (.misfit msg) => .error { err := s!"koan-ref: {name}: the world's script does not fit the run: {msg}", status := 2 }
  | .ok (.done how tr) => do
    let path := match how with
      | .ok o => PathEnd.outcome o
      | .error e => .stuck e
    (endFields (M := mod) (jsonArray (tr.map asmActJson)) path).mapError (noRules name)

/-- All four choice modes consume the same scripted world on every path,
with one keyed oracle for the whole run. -/
def worldRun [Gpu.WorkItem] (mod : Module CoreGpu) (f : Func CoreGpu)
    (args : HVector toType (f.params.map (·.2))) (fuel : Nat) (world : ScriptWorld)
    (mode : Mode) (name : String) : RunReport :=
  let tree := Gpu.worldAsmTree callAnswer asmAnswer (.ofTable world.keyed) mod f args fuel world.rows
  let fields := worldLeafFields mod name
  match mode with
  | .scripted cs => scriptedLeafReport fields name (Machine.scriptFrom Machine.Walker.ofTree constOf tree cs 0)
  | .exhaustive b => exhaustiveLeafReport fields b (Machine.exploreTree tree b)
  | .exhaustiveNaN b nans => exhaustiveNaNLeafReport fields b (Machine.exploreNaNTree tree nans b)
  | .sampled s => sampledLeafReport fields (Machine.sampleTree tree draw ⟨s.toUInt64⟩)

end KoanRef
