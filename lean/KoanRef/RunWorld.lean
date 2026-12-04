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
  ⟨Gpu.opVolatile, Gpu.consumeVolatile mod.layout.entry Gpu.memName read⟩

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

/-- One observed event and its answer. The program and world each name
allocations by handles in this object. -/
def traceActJson [Gpu.WorkItem] (a : Gpu.ScriptActs) : String :=
  let event := match a.event with
    | .inl (.call callee args seen) => jsonObject [("kind", jsonString "call"), ("callee", jsonString callee),
        ("args", jsonArray (args.map worldValueJson)),
        ("seen", jsonArray (seen.map fun us => jsonArray (us.map (jsonString ∘ worldUnitText))))]
    | .inl (.volatileLoad mem loc ty) => jsonObject [("kind", jsonString "volatile-load"),
        ("memory", toString mem), ("location", jsonString (valueText ⟨.ptr mem, loc⟩)), ("type", jsonString (tyText ty))]
    | .inl (.volatileStore mem loc v) => jsonObject [("kind", jsonString "volatile-store"),
        ("memory", toString mem), ("location", jsonString (valueText ⟨.ptr mem, loc⟩)), ("value", worldValueJson v)]
    | .inr impossible => impossible.elim
  let answer := match a.answer with
    | .inl (reply, actions) => jsonObject [("values", jsonArray (reply.map worldValueJson)),
        ("actions", jsonArray (actions.map worldActJson))]
    | .inr _ => jsonObject []
  jsonObject [("event", event), ("answer", answer)]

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
