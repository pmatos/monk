import Koan.Gpu.CallbackRun
import Koan.Execution.CallbackRefine
import Koan.Execution.CallbackFinite
import Koan.Execution.CallbackRuns

/-!
# Admitting real scripted callback executions

The core and GPU share world actions and a core external-call event. An accepted path of the executable world tree belongs to the relational function observation at the same fuel and follows its supplied script. The theorem covers returned memory, faults and exhausted nested prefixes.
-/

namespace Koan.Gpu.Callback

open Memory

variable [WorkItem]

theorem surface_monotone : surface.Monotone := fun _ _ _ _ _ vs seen =>
  .inl ⟨rfl,ExternalCall.map_refines coreVal ExternalCall.coreVal_refines vs,seen⟩

omit [WorkItem] in
theorem lift_coreVal (x : DVal CoreGpu) : Dialect.sum.DVal.toSum (e := GpuExt) (coreVal x) = x := by
  obtain ⟨(_|e),v⟩ := x
  · rfl
  · exact e.elim

theorem answer_injective (x y : CallbackWorld.Payload CoreGpu) (h : surface.answer x = surface.answer y) : x=y := by
  obtain ⟨xs,xa⟩ := x; obtain ⟨ys,ya⟩ := y
  change (Sum.inl (xs.map coreVal,xa) : DialectTrace.Answer CoreGpu) = .inl (ys.map coreVal,ya) at h
  obtain ⟨hvs,rfl⟩ := Prod.ext_iff.1 (Sum.inl.inj h)
  have he := congrArg (List.map (Dialect.sum.DVal.toSum (e := GpuExt))) hvs
  simp [List.map_map, Function.comp_def, lift_coreVal] at he
  cases he; rfl

variable {N : Type} [DecidableEq N] (lay : N → MemLayout) (names : DialectEffects.Mem CoreGpu → N) (items : RunItems)
  (access : CallbackWorld.Permissions CoreGpu)

theorem finite :
    letI := CallbackWorld.markedOps (d := CoreGpu) lay names items
    CallInteraction.Finite (d := CoreGpu) (CallbackWorld.markedResponse (d := CoreGpu) lay (fun n => names (.inl n)) surface access) :=
  CallbackWorld.finite_rules (d := CoreGpu) lay _ names items surface access answer_injective (opsTraceFinite lay names items)

end Koan.Gpu.Callback

namespace Koan.Gpu.Callback

open Memory

variable [WorkItem] {W : Type}

/-- The actual return memory, UB, stuck path or exhausted prefix reported
for a scripted execution belongs to the every-world marked semantics at
that very same fuel. The concrete script accounts for its whole trace. -/
theorem admitted (reader : CallbackWorld.Reader CoreGpu W) (access : CallbackWorld.Permissions CoreGpu)
    (mod : Module CoreGpu) (f : Func CoreGpu) (args : HVector toType (f.params.map (·.2))) (fuel : Nat)
    (script : List W) {p : WorldPath Phases (RunEnd mod)} (h : (worldTree reader access mod f args fuel script).toSet (.ok p)) :
    p.Admitted (CallbackWorld.observedRuns mod.layout.entry id memName mod.runItems surface access id mod f args fuel) ∧
      p.Follows (reader.Fits surface) script := by
  letI := CallbackWorld.tracedOps (d := CoreGpu) mod.layout.entry memName mod.runItems
  letI := CallbackWorld.markedOps (d := CoreGpu) mod.layout.entry memName mod.runItems
  letI := scriptDenote (W := W) mod.layout.entry memName mod.runItems
  let sr := CallbackWorld.scripted (ε := Core.Op) (w := unitsOf mod.layout.entry) reader surface access id
  let initial : Script.State Phases (TraceState Nat (unitsOf mod.layout.entry)) W :=
    ⟨TraceState.init (RunItems.start CoreGpu mod.layout.entry memName mod.runItems), script, []⟩
  have sim := run_sound mod.layout.entry memName mod.runItems reader access mod f args fuel
  have erased := congrArg ExceptT.run (CallbackWorld.erase mod.layout.entry id memName mod.runItems surface access mod f args fuel)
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

end Koan.Gpu.Callback
