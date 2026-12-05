import Koan.Gpu.CallbackRules
import KoanRef.CallbackMachineProof
import KoanRef.CallbackReport

import KoanRef.CallbackProjection
import KoanRef.RunInput
import KoanRef.ScriptStart

/-!
# Running and reporting a scripted world

The command line instantiates the generic call-frame machine at the core
and GPU sum. Its compiled tree is identical to `Gpu.worldTree`, so its
scripted, sampled and exhaustive walks all see the same answers, events
and end memories.
-/

namespace KoanRef

open Koan Memory

/-- Observe the world cursor and, on return, the final memories delivered
by the stack machine. -/
def machineWorldEnd [Gpu.WorkItem] {W : Type} (mod : Module CoreGpu) (total : Nat)
    (r : Machine.ScriptFinish CoreGpu Gpu.ScriptActs Nat W (unitsOf mod.layout.entry)) :=
  Gpu.worldEndParts mod total r.2.remaining r.2.revActs r.2.escaped r.1

/-- The selected volatile operation shares the declaration's scripted state
and resumes the current machine frame with its actual result. -/
def worldOperations [Gpu.WorkItem] {W : Type} (read : Gpu.ReadAnswer W) (mod : Module CoreGpu) :
    Machine.OpHandler CoreGpu Gpu.ScriptActs Nat W (unitsOf mod.layout.entry) :=
  ⟨Gpu.opVolatile, Gpu.consumeVolatile mod.layout.entry Gpu.memName read,
    Gpu.consumeVolatileAs_keeps mod.layout.entry Gpu.memName read Act.inl⟩

/-- The CLI's scripted world tree using the existing state-and-choice machine. -/
def machineWorldTree [Gpu.WorkItem] {W : Type} (read : Gpu.ReadAnswer W) (mod : Module CoreGpu)
    (f : Func CoreGpu) (args : HVector toType (f.params.map (·.2))) (fuel : Nat) (script : List W) :=
  letI := gpuTreeDenote mod.layout.entry Gpu.memName mod.runItems
  let initial : Machine.ScriptState Gpu.ScriptActs Nat W (unitsOf mod.layout.entry) :=
    ⟨TraceState.init (gpuStart mod), script, []⟩
  machineWorldEnd mod script.length <$> Machine.scriptEntry (ε := Core.Op) mod
    (Gpu.consumeCall mod.layout.entry Gpu.memName read) f args fuel initial (worldOperations read mod)

@[csimp] theorem worldTree_eq : @Gpu.worldTree = @machineWorldTree := by
  funext item W read mod f args fuel script
  letI := Gpu.memTreeDenote mod.layout.entry Gpu.memName mod.runItems
  letI := Gpu.scriptDenote mod.layout.entry Gpu.memName mod.runItems read
  letI : DialectExtCall CoreGpu (Gpu.Scripted (W := W) (unitsOf mod.layout.entry)) :=
    ⟨Gpu.scriptCall mod.layout.entry Gpu.memName read⟩
  let initial : Machine.ScriptState Gpu.ScriptActs Nat W (unitsOf mod.layout.entry) :=
    ⟨TraceState.init (gpuStart mod), script, []⟩
  have quiet : Machine.QuietRules (d := CoreGpu) (A := Gpu.ScriptActs) (N := Nat)
      (W := W) (ε := Core.Op) (unit := unitsOf mod.layout.entry) Gpu.opVolatile :=
    ⟨fun o h _ => by
      change dite (Gpu.opVolatile o = true) _ _ = _
      rw [dite_eq_right (by simp [h])], fun _ _ => rfl, fun _ _ _ => rfl⟩
  have eq := Machine.scriptEntry_eq (worldOperations read mod)
    (fun o h _ s => by
      change Gpu.opVolatile o = true at h
      change (dite (Gpu.opVolatile o = true) _ _ :
        Gpu.Scripted (W := W) (unitsOf mod.layout.entry) (HVector toType (returnTypes o))).run s = _
      rw [dite_eq_left h]
      rfl) quiet mod (Gpu.consumeCall mod.layout.entry Gpu.memName read)
    (fun _ _ _ _ => rfl) f args fuel initial
  change Gpu.worldEnd mod script.length <$> _ = machineWorldEnd mod script.length <$> _
  rw [eq, Functor.map_map]
  rfl

/-- A world-tree fault always appears as a program path with its prefix,
so the shared choice-tree carrier cannot introduce an untracked UB. -/
theorem worldTree_tracksUB [Gpu.WorkItem] {W : Type} (read : Gpu.ReadAnswer W)
    (mod : Module CoreGpu) (f : Func CoreGpu) (args : HVector toType (f.params.map (·.2)))
    (fuel : Nat) (script : List W) (reason : String) :
    ¬ (Gpu.worldTree read mod f args fuel script).toSet (.ub reason) := by
  rw [worldTree_eq]
  letI := gpuTreeDenote mod.layout.entry Gpu.memName mod.runItems
  unfold machineWorldTree
  change ¬ (ChoiceTree.bind _ _).toSet _
  rw [ChoiceTree.toSet_bind]
  rintro (⟨_, _, h⟩ | ⟨r, hr, h⟩)
  · cases h
  · exact Machine.scriptEntry_tracksUB _ _ _ _ _ _ r (worldOperations read mod) hr


/-- Values at the world boundary retain their types, including the width
of a variadic argument, and pointers spell their escaped handles. -/
def worldValueJson (v : DVal CoreDialect) : String :=
  jsonObject [("type", jsonString (tyText v.1)), ("value", jsonString (valueText v))]

/-- A unit as seen by the world. The bit value is represented in hex and
pointer fragments name a memory number, a handle, an offset and an index. -/
def worldUnitText : WUnit → String
  | .bits b => "0x" ++ Text.hex b
  | .poison => "poison"
  | .frag m h o i => s!"frag({m},{h.map toString |>.getD "none"},{o},{i})"

/-- The ordered memory action recorded in an external call. The alignment
of an allocation is its actual alignment in units. -/
def worldActJson : WorldAct → String
  | .store h o us => jsonObject [("kind", jsonString "store"), ("handle", toString h),
      ("offset", toString o), ("units", jsonArray (us.map (jsonString ∘ worldUnitText)))]
  | .alloc m n k => jsonObject [("kind", jsonString "alloc"), ("memory", toString m),
      ("size", toString n), ("align", toString (2 ^ k))]
  | .free h => jsonObject [("kind", jsonString "free"), ("handle", toString h)]

/-- The public event, including the typed values and escaped memory of
a call. Other operational events use the same event object on the wire. -/
def worldEventJson [Gpu.WorkItem] : DialectTrace.Event CoreGpu → String
  | .inl (.call callee args seen) => jsonObject [("kind", jsonString "call"), ("callee", jsonString callee),
      ("args", jsonArray (args.map worldValueJson)),
      ("seen", jsonArray (seen.map fun us => jsonArray (us.map (jsonString ∘ worldUnitText))))]
  | .inl (.volatileLoad mem loc ty) => jsonObject [("kind", jsonString "volatile-load"),
      ("memory", toString mem), ("location", jsonString (valueText ⟨.ptr mem, loc⟩)), ("type", jsonString (tyText ty))]
  | .inl (.volatileStore mem loc v) => jsonObject [("kind", jsonString "volatile-store"),
      ("memory", toString mem), ("location", jsonString (valueText ⟨.ptr mem, loc⟩)), ("value", worldValueJson v)]
  | .inr impossible => impossible.elim

/-- A final response retains every typed value and ordered memory action. -/
def worldAnswerJson [Gpu.WorkItem] : DialectTrace.Answer CoreGpu → String
  | .inl (reply, actions) => jsonObject [("values", jsonArray (reply.map worldValueJson)),
      ("actions", jsonArray (actions.map worldActJson))]
  | .inr _ => jsonObject []

/-- One observed event and final answer, through the ordinary world wire format. -/
def traceActJson [Gpu.WorkItem] (a : Gpu.ScriptActs) : String :=
  jsonObject [("event", worldEventJson a.event), ("answer", worldAnswerJson a.answer)]

/-- Format a scripted path in the established run schema. An ill-fitting
script is an argument error in every choice mode. -/
def worldLeafFields [Gpu.WorkItem] (mod : Module CoreGpu) (name : String) :
    LeafFields (ChoiceTree.Leaf Core.Op (Gpu.WorldPath Gpu.ScriptActs (Gpu.RunEnd mod)))
  | .noOutcome op => .error (noRules name op)
  | .ub r => (endFields (M := mod) "[]" (.outcome (.ub r))).mapError (noRules name)
  | .ok (.misfit msg) => .error { err := s!"koan-ref: {name}: the world's script does not fit the run: {msg}", status := 2 }
  | .ok (.done how tr) => do
    let path := match how with
      | .ok o => PathEnd.outcome o
      | .error e => .stuck e
    (endFields (M := mod) (jsonArray (tr.map traceActJson)) path).mapError (noRules name)

/-- All four choice modes consume the same scripted world on every path. -/
def worldRun [Gpu.WorkItem] (mod : Module CoreGpu) (f : Func CoreGpu)
    (args : HVector toType (f.params.map (·.2))) (fuel : Nat) (script : List WorldAnswer)
    (mode : Mode) (name : String) : RunReport :=
  let tree := Gpu.worldTree typedAnswer mod f args fuel script
  let fields := worldLeafFields mod name
  match mode with
  | .scripted cs => scriptedLeafReport fields name (Machine.scriptFrom Machine.Walker.ofTree constOf tree cs 0)
  | .exhaustive b => exhaustiveLeafReport fields b (Machine.exploreTree tree b)
  | .exhaustiveNaN b nans => exhaustiveNaNLeafReport fields b (Machine.exploreNaNTree tree nans b)
  | .sampled s => sampledLeafReport fields (Machine.sampleTree tree draw ⟨s.toUInt64⟩)

end KoanRef

namespace KoanRef.CallbackCalls

open Koan Memory

variable [Gpu.WorkItem]

def reader : CallbackWorld.Reader CoreGpu Raw where
  target := Raw.target
  values ts word := do
    let (vs, actions) ← typedAnswer (ts.map Gpu.coreTy) word.body
    pure ⟨vs.map (Dialect.sum.DVal.toSum (e := GpuExt)), actions⟩

def operation (mod : Module CoreGpu) (access : CallbackWorld.Permissions CoreGpu) :
    Machine.Callback.Response CoreGpu Gpu.Callback.Phases Nat Raw (unitsOf mod.layout.entry) :=
  fun frame params boundary => reader.word Gpu.Callback.surface access id mod frame.s params (returnTypes frame.o.op) boundary

/-- A volatile access inside or outside a callback reads a plain answer from
the same cursor and resumes its own frame. -/
def operations (mod : Module CoreGpu) :
    Machine.OpHandler CoreGpu Gpu.Callback.Phases Nat Raw (unitsOf mod.layout.entry) :=
  ⟨Gpu.opVolatile,
    Gpu.consumeVolatileAs mod.layout.entry Gpu.memName (Gpu.Callback.volatileRead reader) Gpu.Callback.volatileAct,
    Gpu.consumeVolatileAs_keeps mod.layout.entry Gpu.memName _ _⟩

/-- A volatile access records one ordinary phase, so the nesting depth is unchanged. -/
theorem operations_record (mod : Module CoreGpu) : Machine.Callback.RecordsOps (operations mod) := by
  intro n op h args s hs
  rcases Gpu.consumeVolatileAs_step mod.layout.entry Gpu.memName (Gpu.Callback.volatileRead reader)
    Gpu.Callback.volatileAct op h args s with same | ⟨_, a, _, acts⟩
  · change CallbackTrace.Recorded n (Gpu.consumeVolatileAs _ _ _ _ op h args s).2.revActs
    rw [same]; exact hs
  · change CallbackTrace.Recorded n (Gpu.consumeVolatileAs _ _ _ _ op h args s).2.revActs
    rw [acts]; exact CallbackTrace.Recorded.next (n := n) (Gpu.Callback.volatileAct a) hs

def entry (mod : Module CoreGpu) (access : CallbackWorld.Permissions CoreGpu) (f : Func CoreGpu)
    (args : HVector toType (f.params.map (·.2))) (fuel : Nat) (script : List Raw) :
    ChoiceTree Core.Op (Gpu.WorldPath Gpu.Callback.Phases (Gpu.RunEnd mod)) :=
  letI := gpuTreeDenote mod.layout.entry Gpu.memName mod.runItems
  let initial : Machine.ScriptState Gpu.Callback.Phases Nat Raw (unitsOf mod.layout.entry) :=
    ⟨TraceState.init (gpuStart mod), script, []⟩
  let finish (r : Machine.ScriptFinish CoreGpu Gpu.Callback.Phases Nat Raw (unitsOf mod.layout.entry)) :=
    Gpu.worldEndParts mod script.length r.2.remaining r.2.revActs r.2.escaped r.1
  finish <$> Machine.Callback.entry mod (operation mod access) f args fuel initial (operations mod)

/-- Reading a concrete world word on the CLI implements the same typed
response, state update and act as the dialect's semantic reader. -/
theorem operation_implements (mod : Module CoreGpu) (access : CallbackWorld.Permissions CoreGpu) :
    Machine.Callback.Implements (ε := Core.Op) mod (CallbackWorld.scripted reader Gpu.Callback.surface access id)
      (operation mod access) := by
  intro fr params phase s
  simp only [CallbackWorld.scripted, ExceptT.run_mk, Machine.Callback.consume, operation]
  cases s.remaining with
  | nil => rfl
  | cons word _ =>
    dsimp only
    cases reader.word Gpu.Callback.surface access id mod fr.s params (returnTypes fr.o.op) phase word s.state with
    | error _ => rfl
    | ok r => rcases r with ⟨next,act,after⟩; rfl

/-- The CLI reader records whether execution entered or returned to the
world, together with the actual grant or final answer. -/
theorem operation_records (mod : Module CoreGpu) (access : CallbackWorld.Permissions CoreGpu) :
    Machine.Callback.RecordsPhase (operation mod access) :=
  fun _ _ _ _ _ _ _ _ h => CallbackWorld.Reader.word_depth h

/-- Every reported end of the CLI's callback machine, including one whose
trace holds volatile accesses inside callbacks, has a public projection. -/
theorem run_projects (mod : Module CoreGpu) (access : CallbackWorld.Permissions CoreGpu) (f : Func CoreGpu)
    (args : HVector toType (f.params.map (·.2))) (fuel : Nat) (initial : TraceState Nat (unitsOf mod.layout.entry))
    (words : List Raw) (out : Machine.ScriptFinish CoreGpu Gpu.Callback.Phases Nat Raw (unitsOf mod.layout.entry))
    (h : (letI := gpuTreeDenote mod.layout.entry Gpu.memName mod.runItems
      Machine.Callback.entry (ε := Core.Op) mod (operation mod access) f args fuel ⟨initial, words, []⟩
        (operations mod)).toSet (.ok out)) :
    ∃ tr, CallbackTrace.project out.2.revActs.reverse = some tr ∧
      tr.flatMap CallbackTrace.Observation.phases = out.2.revActs.reverse :=
  letI := gpuTreeDenote mod.layout.entry Gpu.memName mod.runItems
  Machine.Callback.entry_projects mod (operation mod access) (operation_records mod access)
    (operations mod) (operations_record mod) f args fuel initial words out h

/-- The four CLI walkers share the exact tree of the mathematical scripted
function, including calls from inside callbacks. -/
theorem entry_eq (mod : Module CoreGpu) (access : CallbackWorld.Permissions CoreGpu) (f : Func CoreGpu)
    (args : HVector toType (f.params.map (·.2))) (fuel : Nat) (script : List Raw) :
    Gpu.Callback.worldTree reader access mod f args fuel script = entry mod access f args fuel script := by
  letI := Gpu.memTreeDenote mod.layout.entry Gpu.memName mod.runItems
  letI := Gpu.Callback.scriptDenote mod.layout.entry Gpu.memName mod.runItems reader
  let response := CallbackWorld.scripted (ε := Core.Op) (w := unitsOf mod.layout.entry) reader Gpu.Callback.surface access id
  let initial : Machine.ScriptState Gpu.Callback.Phases Nat Raw (unitsOf mod.layout.entry) :=
    ⟨TraceState.init (gpuStart mod), script, []⟩
  have quiet : Machine.QuietRules (d := CoreGpu) (A := Gpu.Callback.Phases) (N := Nat)
      (W := Raw) (ε := Core.Op) (unit := unitsOf mod.layout.entry) Gpu.opVolatile :=
    ⟨fun o h _ => by
      change dite (Gpu.opVolatile o = true) _ _ = _
      rw [dite_eq_right (by simp [h])], fun _ _ => rfl, fun _ _ _ => rfl⟩
  have h := Machine.Callback.entry_eq (operations mod)
    (fun o h _ s => by
      change Gpu.opVolatile o = true at h
      change (dite (Gpu.opVolatile o = true) _ _ :
        Gpu.Callback.Scripted (W := Raw) (unitsOf mod.layout.entry) (HVector toType (returnTypes o))).run s = _
      rw [dite_eq_left h]
      rfl) quiet mod response (operation mod access) (operation_implements mod access)
    f args fuel initial
  change Gpu.worldEnd mod script.length <$> _ = _ <$> _
  rw [h, Functor.map_map]
  rfl

/-- Each interpreter path at a supplied callback script has its original
trace, returned memory or exhausted prefix in the relational semantics at
the same budget. Its acts consume the typed words of that script in order. -/
theorem entry_admitted (mod : Module CoreGpu) (access : CallbackWorld.Permissions CoreGpu) (f : Func CoreGpu)
    (args : HVector toType (f.params.map (·.2))) (fuel : Nat) (words : List Raw)
    {p : Gpu.WorldPath Gpu.Callback.Phases (Gpu.RunEnd mod)} (h : (entry mod access f args fuel words).toSet (.ok p)) :
    p.Admitted (CallbackWorld.observedRuns mod.layout.entry id Gpu.memName mod.runItems
      Gpu.Callback.surface access id mod f args fuel) ∧ p.Follows (reader.Fits Gpu.Callback.surface) words := by
  rw [← entry_eq] at h
  exact Gpu.Callback.admitted reader access mod f args fuel words h

def valuesJson (values : List (DVal CoreGpu)) :=
  jsonArray (values.map fun v => worldValueJson (Gpu.coreVal v))

def format : CallbackReport.Format (DialectTrace.Event CoreGpu) (DialectTrace.Answer CoreGpu)
    (CallbackWorld.Request CoreGpu) (CallbackWorld.Returned CoreGpu) where
  event := worldEventJson
  answer := worldAnswerJson
  requestFields r := "\"callee\":" ++ jsonString r.name ++ ",\"args\":" ++ valuesJson r.values ++
    ",\"actions\":" ++ jsonArray (r.actions.map worldActJson)
  returned r := jsonObject [("values", valuesJson r.values),
    ("seen", jsonArray (r.seen.map fun us => jsonArray (us.map (jsonString ∘ worldUnitText))))]

def leafFields (mod : Module CoreGpu) (name : String) :
    LeafFields (ChoiceTree.Leaf Core.Op (Gpu.WorldPath Gpu.Callback.Phases (Gpu.RunEnd mod)))
  | .noOutcome op => .error (noRules name op)
  | .ub r => (endFields (M := mod) "[]" (.outcome (.ub r))).mapError (noRules name)
  | .ok (.misfit msg) => .error { err := s!"koan-ref: {name}: the world's script does not fit the run: {msg}", status := 2 }
  | .ok (.done how tr) => do
    let some projected := CallbackTrace.project tr | throw { err := "orphan callback return", status := 1 }
    let path := match how with
      | .ok o => PathEnd.outcome o
      | .error e => .stuck e
    (endFields (M := mod) (CallbackReport.render format projected) path).mapError (noRules name)

def run (mod : Module CoreGpu) (access : CallbackWorld.Permissions CoreGpu) (f : Func CoreGpu)
    (args : HVector toType (f.params.map (·.2))) (fuel : Nat) (script : List Raw)
    (mode : Mode) (name : String) : RunReport :=
  let tree := entry mod access f args fuel script
  let fields := leafFields mod name
  match mode with
  | .scripted cs => scriptedLeafReport fields name (Machine.scriptFrom Machine.Walker.ofTree constOf tree cs 0)
  | .exhaustive b => exhaustiveLeafReport fields b (Machine.exploreTree tree b)
  | .exhaustiveNaN b nans => exhaustiveNaNLeafReport fields b (Machine.exploreNaNTree tree nans b)
  | .sampled s => sampledLeafReport fields (Machine.sampleTree tree draw ⟨s.toUInt64⟩)

end KoanRef.CallbackCalls
