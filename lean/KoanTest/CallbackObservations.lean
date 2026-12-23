import KoanRef.RunWorld

/-! The same typed request at the same actual call site can exhaust inside an
eligible callback or fault at the declaration's promise. Both ordered paths
are admitted and expose the still-open invocation. -/

namespace KoanTest.CallbackObservations

open Koan KoanRef

local instance : Gpu.WorkItem := .single

private def instr (op : Core.Op) : Operation CoreGpu :=
  { results := [], op := .inl op, operands := [], succs := [], regions := [], loc := 0 }

private abbrev function (name : Name) (ops : List (Operation CoreGpu)) : Func CoreGpu :=
  { name, params := [], results := [], body := {blocks := [{label := "entry",params := [],body := ops}]} }

private def target := function "cb" [instr (.ret [])]
private abbrev caller := function "start" [instr (.call "outside" [] [] []),instr (.ret [])]
private def mod : Module CoreGpu :=
  { items := [.func caller,.func target,.extern {name := "outside",params := [],results := []}],locs := [] }

private def rights (promised : Bool) : CallbackWorld.Permissions CoreGpu := ⟨fun f => f.name == "cb",fun _ => promised⟩
private def words : List CallbackCalls.Raw := [⟨some "cb",⟨[],[]⟩⟩]
private def request : Gpu.Callback.Phases := ⟨.inl (.inl (.call "outside" [] [])),.inr ⟨⟨[],[]⟩,"cb"⟩⟩

private abbrev state := TraceState.init (RunItems.start CoreGpu mod.layout.entry Gpu.memName mod.runItems)
private def choose : CallbackWorld.Choice CoreGpu := .callback ⟨⟨[],[]⟩,"cb"⟩

private theorem empty_escape : state.escapeCall id [] = state := by
  change state.reach id 0 = state
  rw [TraceState.reach]
  rfl

-- The same choice opens the named function or records the attempted callback before UB.
example : CallbackWorld.respond Gpu.Callback.surface (rights false) id mod "outside" [] []
    (.invoke []) state (.ok (.invoke target [],[request],state)) := by
  refine ⟨choose,⟨.ok (.invoke target []),request,state⟩,?_,rfl⟩
  unfold CallbackWorld.step
  simp only [choose,CallBoundary.values,show HasPtrs.ptrs ([] : List (DVal CoreGpu)) = [] from rfl,empty_escape]
  rfl

example : CallbackWorld.respond Gpu.Callback.surface (rights true) id mod "outside" [] []
    (.invoke []) state (.error ("external declaration @outside promised nocallback",[request])) := by
  refine ⟨choose,⟨.error "external declaration @outside promised nocallback",request,state⟩,?_,rfl⟩
  unfold CallbackWorld.step
  simp only [choose,CallBoundary.values,show HasPtrs.ptrs ([] : List (DVal CoreGpu)) = [] from rfl,empty_escape]
  rfl

private def actual (promise : Bool) :=
  (CallbackCalls.run mod (rights promise) caller .nil 1 words (.scripted []) "start").out

-- With only the call instruction's fuel the eligible body has yet to run.
#guard (actual false).contains r##"{"kind":"fuel-exhausted","trace":[{"event":{"kind":"call","callee":"outside","args":[],"seen":[]},"callbacks":[{"callee":"cb","args":[],"actions":[],"trace":[]}]}]"##
#guard (actual true).contains r##"{"kind":"ub","reason":"external declaration @outside promised nocallback","trace":[{"event":{"kind":"call","callee":"outside","args":[],"seen":[]},"callbacks":[{"callee":"cb","args":[],"actions":[],"trace":[]}]}]"##

end KoanTest.CallbackObservations
