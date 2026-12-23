import Koan.Gpu.AsmCallbackRules
import KoanRef.AsmOperations
import KoanRef.RunWorld

/-!
# The callback machine with assembly

The generic call-frame machine runs a core and GPU world whose acts are
the phases of `Gpu.AsmCallback.Phases`. The world's callback reader
answers each external call and callback request, and a volatile access
reads a plain answer through the same reader. Assembly is installed over
that handler (`withAssembly`): an observable block takes the next ordered
word through the assembly reader, and a block without `observable` takes
its keyed row from one oracle for the whole run. All of them share one
cursor, inside callbacks and around them. The machine's tree is
`Gpu.AsmCallback.worldTree` for every module, a marked external call's
frame included; for a module with no marked declaration (until #353),
every reported path is admitted by the observed callback runs with
assembly, and every reported end has a public projection of its nested
trace.
-/

namespace KoanRef.AsmCallbackCalls

open Koan Memory

variable [Gpu.WorkItem] {W : Type} (reader : CallbackWorld.Reader CoreGpu W) (readAsm : Gpu.ReadAsm W)
  (oracle : Core.AsmOracle Nat)

/-- A volatile access inside or outside a callback reads a plain answer
from the cursor through the callback reader and resumes its own frame. -/
def volatileOps (mod : Module CoreGpu) :
    Machine.OpHandler CoreGpu Gpu.AsmCallback.Phases Nat W (unitsOf mod.layout.entry) :=
  ⟨Gpu.opVolatile,
    Gpu.consumeVolatileAs mod.layout.entry Gpu.memName (Gpu.Callback.volatileRead reader) Gpu.AsmCallback.volatilePhase,
    Gpu.consumeVolatileAs_keeps mod.layout.entry Gpu.memName _ _⟩

/-- The selected operations: assembly at the oracle, installed over the
volatile accesses. -/
def operations (mod : Module CoreGpu) :
    Machine.OpHandler CoreGpu Gpu.AsmCallback.Phases Nat W (unitsOf mod.layout.entry) :=
  withAssembly (volatileOps reader mod) (fun n => Gpu.memName (.inl n)) Gpu.AsmCallback.assemblyPhase readAsm oracle

/-- An external call or a callback reads its word through the callback reader. -/
def operation (mod : Module CoreGpu) (access : CallbackWorld.Permissions CoreGpu) :
    Machine.Callback.Response CoreGpu Gpu.AsmCallback.Phases Nat W (unitsOf mod.layout.entry) :=
  fun frame params results boundary =>
    reader.word Gpu.AsmCallback.surface access id mod frame.s params results boundary

/-- A volatile access records one ordinary phase, so the nesting depth is unchanged. -/
theorem volatileOps_record (mod : Module CoreGpu) : Machine.Callback.RecordsOps (volatileOps reader mod) := by
  intro n op h args s hs
  rcases Gpu.consumeVolatileAs_step mod.layout.entry Gpu.memName (Gpu.Callback.volatileRead reader)
    Gpu.AsmCallback.volatilePhase op h args s with same | ⟨_, a, _, acts⟩
  · change CallbackTrace.Recorded n (Gpu.consumeVolatileAs _ _ _ _ op h args s).2.revActs
    rw [same]; exact hs
  · change CallbackTrace.Recorded n (Gpu.consumeVolatileAs _ _ _ _ op h args s).2.revActs
    rw [acts]; exact CallbackTrace.Recorded.next (n := n) (Gpu.AsmCallback.volatilePhase a) hs

/-- Assembly and volatile accesses record only ordinary phases, at any
callback depth. -/
theorem operations_record (mod : Module CoreGpu) :
    Machine.Callback.RecordsOps (operations reader readAsm oracle mod) := by
  intro n op h args s hs
  exact withAssembly_records (volatileOps reader mod) _ _ _ _ (CallbackTrace.Recorded n)
    (fun act _ held => CallbackTrace.Recorded.next (n := n) (Gpu.AsmCallback.assemblyPhase act) held)
    (fun op h args s held => volatileOps_record reader mod n op h args s held) op h args s hs

/-- The machine's tree of a function at a script, with callbacks and
assembly, each end observed as `Gpu.worldEndParts` observes it. -/
def entry (mod : Module CoreGpu) (access : CallbackWorld.Permissions CoreGpu) (f : Func CoreGpu)
    (args : HVector toType (f.params.map (·.2))) (fuel : Nat) (script : List W) :
    ChoiceTree Core.Op (Gpu.WorldPath Gpu.AsmCallback.Phases (Gpu.RunEnd mod)) :=
  letI := gpuTreeDenote mod.layout.entry Gpu.memName mod.runItems
  let initial : Machine.ScriptState Gpu.AsmCallback.Phases Nat W (unitsOf mod.layout.entry) :=
    ⟨TraceState.init (gpuStart mod), script, []⟩
  let finish (r : Machine.ScriptFinish CoreGpu Gpu.AsmCallback.Phases Nat W (unitsOf mod.layout.entry)) :=
    Gpu.worldEndParts mod script.length r.2.remaining r.2.revActs r.2.escaped r.1
  finish <$> Machine.Callback.entry mod (operation reader mod access) f args fuel initial
    (operations reader readAsm oracle mod)

/-- Reading a word at a call or callback implements the same typed
response, state update and act as the semantic scripted world. -/
theorem operation_implements (mod : Module CoreGpu) (access : CallbackWorld.Permissions CoreGpu) :
    Machine.Callback.Implements (ε := Core.Op) mod
      (CallbackWorld.scripted reader Gpu.AsmCallback.surface access id) (operation reader mod access) := by
  intro fr params results phase s
  simp only [CallbackWorld.scripted, ExceptT.run_mk, Machine.Callback.consume, operation]
  cases s.remaining with
  | nil => rfl
  | cons word _ =>
    dsimp only
    cases reader.word Gpu.AsmCallback.surface access id mod fr.s params results phase word s.state with
    | error _ => rfl
    | ok r => rcases r with ⟨next, act, after⟩; rfl

/-- The reader records whether execution entered or returned to the world,
together with the actual grant or final answer. -/
theorem operation_records (mod : Module CoreGpu) (access : CallbackWorld.Permissions CoreGpu) :
    Machine.Callback.RecordsPhase (operation reader mod access) :=
  fun _ _ _ _ _ _ _ _ _ h => CallbackWorld.Reader.word_depth h

/-- Every reported end of the machine, including one whose trace holds
assembly and volatile accesses inside callbacks, has a public projection
that expands to exactly its trace. -/
theorem run_projects (mod : Module CoreGpu) (access : CallbackWorld.Permissions CoreGpu) (f : Func CoreGpu)
    (args : HVector toType (f.params.map (·.2))) (fuel : Nat) (initial : TraceState Nat (unitsOf mod.layout.entry))
    (words : List W) (out : Machine.ScriptFinish CoreGpu Gpu.AsmCallback.Phases Nat W (unitsOf mod.layout.entry))
    (h : (letI := gpuTreeDenote mod.layout.entry Gpu.memName mod.runItems
      Machine.Callback.entry (ε := Core.Op) mod (operation reader mod access) f args fuel ⟨initial, words, []⟩
        (operations reader readAsm oracle mod)).toSet (.ok out)) :
    ∃ tr, CallbackTrace.project out.2.revActs.reverse = some tr ∧
      tr.flatMap CallbackTrace.Observation.phases = out.2.revActs.reverse :=
  letI := gpuTreeDenote mod.layout.entry Gpu.memName mod.runItems
  Machine.Callback.entry_projects mod (operation reader mod access) (operation_records reader mod access)
    (operations reader readAsm oracle mod) (operations_record reader readAsm oracle mod) f args fuel initial words out h

/-- The machine's tree is exactly the scripted world tree with callbacks and
assembly, including assembly and calls from inside callbacks. -/
theorem entry_eq (mod : Module CoreGpu) (access : CallbackWorld.Permissions CoreGpu)
    (f : Func CoreGpu)
    (args : HVector toType (f.params.map (·.2))) (fuel : Nat) (script : List W) :
    Gpu.AsmCallback.worldTree reader readAsm access oracle mod f args fuel script =
      entry reader readAsm oracle mod access f args fuel script := by
  letI := Gpu.memTreeDenote mod.layout.entry Gpu.memName mod.runItems
  letI := Gpu.AsmCallback.scriptDenote mod.layout.entry Gpu.memName mod.runItems reader readAsm oracle
  let response := CallbackWorld.scripted (ε := Core.Op) (w := unitsOf mod.layout.entry) reader
    Gpu.AsmCallback.surface access id
  let ops := operations reader readAsm oracle mod
  let initial : Machine.ScriptState Gpu.AsmCallback.Phases Nat W (unitsOf mod.layout.entry) :=
    ⟨TraceState.init (gpuStart mod), script, []⟩
  have quiet : Machine.QuietRules (d := CoreGpu) (A := Gpu.AsmCallback.Phases) (N := Nat)
      (W := W) (ε := Core.Op) (unit := unitsOf mod.layout.entry) ops.select :=
    ⟨fun o h _ => by
      change (Gpu.opAssembly o || Gpu.opVolatile o) = false at h
      rw [Bool.or_eq_false_iff] at h
      change dite (Gpu.opAssembly o = true) _ _ = _
      rw [dite_eq_right (by simp [h.1]), dite_eq_right (by simp [h.2])], fun _ _ => rfl, fun _ _ _ => rfl,
      fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  have agrees : ops.Agrees (ε := Core.Op) := by
    intro o h args s
    change (dite (Gpu.opAssembly o = true) _ _ : Gpu.AsmCallback.Scripted (W := W) _ _).run s = _
    by_cases ha : Gpu.opAssembly o = true
    · rw [dite_eq_left ha]
      simp only [ops, operations, withAssembly, dite_eq_left ha]
      rfl
    · have hv : Gpu.opVolatile o = true := by
        change (Gpu.opAssembly o || Gpu.opVolatile o) = true at h
        simpa [ha] using h
      rw [dite_eq_right ha, dite_eq_left hv]
      simp only [ops, operations, withAssembly, dite_eq_right ha]
      rfl
  have h := Machine.Callback.entry_eq ops agrees quiet mod response (operation reader mod access)
    (operation_implements reader mod access) f args fuel initial
  change Gpu.worldEnd mod script.length <$> _ = _ <$> _
  rw [h, Functor.map_map]
  rfl

/-- Each machine path at a script has its trace, returned memory, fault or
exhausted prefix in the observed callback runs with assembly at the same
budget and oracle. Its acts consume the words of that script in order. -/
theorem entry_admitted (mod : Module CoreGpu) (hU : mod.Unmarked) (access : CallbackWorld.Permissions CoreGpu)
    (f : Func CoreGpu)
    (args : HVector toType (f.params.map (·.2))) (fuel : Nat) (words : List W)
    {p : Gpu.WorldPath Gpu.AsmCallback.Phases (Gpu.RunEnd mod)}
    (h : (entry reader readAsm oracle mod access f args fuel words).toSet (.ok p)) :
    p.Admitted (Gpu.AsmCallback.observedRuns mod.layout.entry Gpu.memName mod.runItems oracle id access id
      mod f args fuel) ∧ p.Follows (Gpu.AsmCallback.Fits reader readAsm) words := by
  rw [← entry_eq _ _ _ mod] at h
  exact Gpu.AsmCallback.admitted reader readAsm access oracle mod hU f args fuel words h

end KoanRef.AsmCallbackCalls

namespace KoanRef.AsmCallbackCalls

open Koan KoanRef.CallbackReport


/-- The answer of an assembly-aware phase, as a world response. -/
def asmCallbackAnswerJson [Gpu.WorkItem] (a : Core.AsmTraceAnswer) : String :=
  match a with
  | .returned pair => worldAnswerJson (.inl pair)
  | .ub reason => jsonObject [("ub", jsonString reason)]

/-- The format of a public callback trace whose ordinary events include
assembly and whose answers may carry an assembly fault. -/
def callbackFormat [Gpu.WorkItem] : Format Core.Event Core.AsmTraceAnswer
    (CallbackWorld.Request CoreGpu) (CallbackWorld.Returned CoreGpu) where
  event := worldEventJson ∘ Sum.inl
  answer := asmCallbackAnswerJson
  requestFields r := "\"callee\":" ++ jsonString r.name ++
    ",\"args\":" ++ jsonArray (r.values.map (worldValueJson ∘ Gpu.coreVal)) ++
    ",\"actions\":" ++ jsonArray (r.actions.map worldActJson)
  returned r := jsonObject
    [("values", jsonArray (r.values.map (worldValueJson ∘ Gpu.coreVal))),
     ("seen", jsonArray (r.seen.map (jsonArray ∘ List.map (jsonString ∘ worldUnitText))))]

/-- Format one callback-aware path, including nested assembly events. -/
def callbackLeafFields [Gpu.WorkItem] (mod : Module CoreGpu) (name : String) :
    LeafFields (ChoiceTree.Leaf Core.Op
      (Gpu.WorldPath Gpu.AsmCallback.Phases (Gpu.RunEnd mod))) :=
  fun leaf => match leaf with
  | .noOutcome op => .error (noRules name op)
  | .ub r => (endFields (M := mod) "[]" (.outcome (.ub r))).mapError (noRules name)
  | .ok (.misfit msg) =>
    .error { err := s!"koan-ref: {name}: the world's script does not fit the run: {msg}", status := 2 }
  | .ok (.done how tr) => do
    let some projected := CallbackTrace.project tr | throw { err := s!"koan-ref: {name}: orphan callback return", status := 1 }
    let path := match how with
      | .ok o => PathEnd.outcome o
      | .error e => .stuck e
    (endFields (M := mod) (CallbackReport.render callbackFormat projected) path).mapError (noRules name)

/-- Run a callback-aware world with one ordered script and one keyed oracle. -/
def run [Gpu.WorkItem] {W : Type} (reader : CallbackWorld.Reader CoreGpu W)
    (readAsm : Gpu.ReadAsm W) (access : CallbackWorld.Permissions CoreGpu)
    (oracle : Core.AsmOracle Nat) (mod : Module CoreGpu) (f : Func CoreGpu)
    (args : HVector toType (f.params.map (·.2))) (fuel : Nat) (script : List W)
    (mode : Mode) (name : String) : RunReport :=
  let tree := entry reader readAsm oracle mod access f args fuel script
  let fields := callbackLeafFields mod name
  match mode with
  | .scripted cs => scriptedLeafReport fields name (Machine.scriptFrom Machine.Walker.ofTree constOf tree cs 0)
  | .exhaustive b => exhaustiveLeafReport fields b (Machine.exploreTree tree b)
  | .exhaustiveNaN b nans =>
    exhaustiveNaNLeafReport fields b (Machine.exploreNaNTree tree nans b)
  | .sampled s => sampledLeafReport fields (Machine.sampleTree tree draw ⟨s.toUInt64⟩)

end KoanRef.AsmCallbackCalls
