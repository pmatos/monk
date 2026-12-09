import Koan.Gpu.AsmCallbackRun

/-!
# Admitting scripted runs with callbacks and assembly

Each path that the scripted world tree with callbacks and assembly reports
is admitted by the observed callback runs with assembly at the same fuel
and the same keyed oracle: its returned values and memories, its fault, its
stuck end or its exhausted prefix, with the whole nested trace, assembly
inside callbacks included. The path consumes the whole script, one fitting
word per visible act. A script that cannot answer the run is a diagnostic,
not a program behaviour.
-/

namespace Koan.Gpu.AsmCallback

open Memory

variable [WorkItem] {W : Type}

/-- The actual return memory, fault, stuck path or exhausted prefix that a
scripted run with callbacks and assembly reports belongs to the marked
every-world runs over the combined rule at the same oracle and fuel. The
script accounts for the whole trace. -/
theorem admitted (reader : CallbackWorld.Reader CoreGpu W) (readAsm : ReadAsm W)
    (access : CallbackWorld.Permissions CoreGpu) (oracle : Core.AsmOracle Nat)
    (mod : Module CoreGpu) (hU : mod.Unmarked) (f : Func CoreGpu) (args : HVector toType (f.params.map (·.2))) (fuel : Nat)
    (script : List W) {p : WorldPath Phases (RunEnd mod)}
    (h : (worldTree reader readAsm access oracle mod f args fuel script).toSet (.ok p)) :
    p.Admitted (observedRuns mod.layout.entry memName mod.runItems oracle id access id mod f args fuel) ∧
      p.Follows (Fits reader readAsm) script := by
  let ops := opsAt mod.layout.entry memName mod.runItems oracle
  letI := CallbackRunsWith.tracedOps mod.layout.entry ops
  letI := CallbackRunsWith.markedOps mod.layout.entry ops
  letI := scriptDenote mod.layout.entry memName mod.runItems reader readAsm oracle
  let sr := CallbackWorld.scripted (ε := Core.Op) (w := unitsOf mod.layout.entry) reader surface access id
  let initial : Script.State Phases (TraceState Nat (unitsOf mod.layout.entry)) W :=
    ⟨TraceState.init (RunItems.start CoreGpu mod.layout.entry memName mod.runItems), script, []⟩
  have sim := run_sound mod.layout.entry memName mod.runItems reader readAsm access oracle mod hU f args fuel
  have erased := congrArg ExceptT.run (CallbackRunsWith.erase mod.layout.entry id ops surface access mod f args fuel)
  change ((f.run (interaction := .ofResponses sr) mod args fuel).run.run initial).bind _ |>.toSet (.ok p) at h
  rw [ChoiceTree.toSet_bind] at h
  rcases h with ⟨⟨res, out⟩, hrun, he⟩ | ⟨_, _, he⟩
  · cases he
    have hy := sim initial res out hrun
    cases res with
    | error err =>
      cases err with
      | misfit why => exact ⟨trivial, trivial⟩
      | ub r =>
        obtain ⟨tr, hrec, ht⟩ := hy
        have ht := (congrFun (congrFun erased initial.state) _).mpr ht
        obtain ⟨(⟨r', mt⟩ | ⟨a, mt, s'⟩), hx, he⟩ := ht
        · simp only [TraceEnd.mapActs, Except.error.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, hmt⟩ := he
          simp only [worldEnd, Script.packResult, worldEndParts]
          split
          · exact ⟨trivial, trivial⟩
          · rename_i hrest
            have empty : out.remaining = [] := by simpa using hrest
            refine ⟨⟨mt, ⟨_, hx, rfl⟩, by simpa [hrec.revActs, initial, Step.actsOf] using hmt.symm⟩, ?_⟩
            simpa [WorldPath.Follows, hrec.revActs, initial, empty] using hrec.consumed
        · cases he
    | ok x =>
      obtain ⟨tr, hrec, ht⟩ := hy
      have ht := (congrFun (congrFun erased initial.state) _).mpr ht
      obtain ⟨(⟨r', mt⟩ | ⟨a, mt, s'⟩), hx, he⟩ := ht
      · cases he
      · simp only [TraceEnd.mapActs, Except.ok.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, hmt, rfl⟩ := he
        rcases x with (e | (vs | _)) <;> simp only [worldEnd, Script.packResult, worldEndParts] <;> split
        all_goals first
          | exact ⟨trivial, trivial⟩
          | rename_i hrest
            have empty : out.remaining = [] := by simpa using hrest
            refine ⟨⟨mt, ⟨_, hx, rfl⟩, by simpa [hrec.revActs, initial, Step.actsOf] using hmt.symm⟩, ?_⟩
            simpa [WorldPath.Follows, hrec.revActs, initial, empty] using hrec.consumed
  · cases he

end Koan.Gpu.AsmCallback
