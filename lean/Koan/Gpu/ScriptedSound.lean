import Koan.Gpu.ScriptedRuns

/-!
# Scripted outcomes in the observed semantics

At a given fuel budget, the reference tree records the same events,
results, undefined behaviour and exhaustion prefix as a path of the traced
interpreter. Each accepted path accounts for the complete input script.
-/

namespace Koan.Gpu

open Memory

variable [WorkItem] {W : Type}

/-- The bounded traced interpreter admits a reported path at the same fuel.
This includes the prefix that the program showed before a fuel limit or a
stuck instruction. A script diagnostic is not a program behaviour. -/
def WorldPath.Admitted {A R : Type} (bounded : TRun A R) : WorldPath A R → Prop
  | .misfit _ => True
  | .done (.error e) tr => ∃ mt, bounded (.ok (.error e, mt)) ∧ Step.actsOf mt = tr
  | .done (.ok .fuelExhausted) tr => ∃ mt, bounded (.ok (.ok .fuelExhausted, mt)) ∧ Step.actsOf mt = tr
  | .done (.ok (.ub r)) tr => ∃ mt, bounded (.error (r, mt)) ∧ Step.actsOf mt = tr
  | .done (.ok (.ret vs)) tr => ∃ mt, bounded (.ok (.ok (.ret vs), mt)) ∧ Step.actsOf mt = tr

/-- The accepted execution consumed the entire external script, using one
matching typed answer per visible act. -/
def WorldPath.Follows {W A R : Type} (fits : W → A → Prop) (answers : List W) : WorldPath A R → Prop
  | .misfit _ => True
  | .done _ tr => Script.Consumes fits answers tr []

/-- Each observed path of the executable scripted tree has exactly its trace
and final observation in the installed semantics of the parsed function. -/
theorem worldTree_admitted (read : ReadAnswer W) (mod : Module CoreGpu) (f : Func CoreGpu)
    (args : HVector toType (f.params.map (·.2))) (fuel : Nat) (script : List W)
    {p : WorldPath ScriptActs (RunEnd mod)} (h : (worldTree read mod f args fuel script).toSet (.ok p)) :
    p.Admitted (f.observedRuns mod.layout.entry memName mod.runItems id mod args fuel) ∧
      p.Follows (AnswerFits read) script := by
  letI := DialectTrace.traceAt (d := CoreGpu) mod.layout.entry memName mod.runItems
  letI := DialectTrace.stepAt (d := CoreGpu) mod.layout.entry memName mod.runItems
  letI := scriptDenote (W := W) mod.layout.entry memName mod.runItems
  letI : DialectExtCall CoreGpu (Scripted (W := W) (unitsOf mod.layout.entry)) :=
    ⟨scriptCall mod.layout.entry memName read⟩
  let initial : Script.State ScriptActs (TraceState Nat (unitsOf mod.layout.entry)) W :=
    ⟨TraceState.init (RunItems.start CoreGpu mod.layout.entry memName mod.runItems), script, []⟩
  have sim := Script.Sound.run (scriptRules mod.layout.entry memName mod.runItems read) mod f args fuel
  have erased := congrArg ExceptT.run (Func.run_eraseSteps mod.layout.entry memName mod.runItems mod f args fuel)
  change ((f.run (m := Scripted (W := W) _) mod args fuel).run.run initial).bind _ |>.toSet (.ok p) at h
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
        rw [← erased] at ht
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
      rw [← erased] at ht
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

end Koan.Gpu
