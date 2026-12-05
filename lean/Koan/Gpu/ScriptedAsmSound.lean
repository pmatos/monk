import Koan.Gpu.ScriptedAsmWorld

/-!
# Scripted assembly paths in the traced semantics

Each path that the scripted tree with assembly reports, short of a script
diagnostic, is a path of the traced run at the same fuel and oracle: the
same trace, and the same values, memories and escapes at a return. The
path consumes the whole script, one fitting line per observable act.
-/

namespace Koan.Gpu

open Memory

variable [WorkItem] {W : Type}

/-- The traced run admits a reported path, with its trace. -/
def WorldPath.Traced (mod : Module CoreGpu)
    (bounded : TraceEnd AsmActs (TraceState Nat (unitsOf mod.layout.entry))
      (Except Stuck (Result (List (DVal CoreGpu)))) → Prop) :
    WorldPath AsmActs (RunEnd mod) → Prop
  | .misfit _ => True
  | .done (.error e) tr => ∃ s, bounded (.ok (.error e, tr, s))
  | .done (.ok .fuelExhausted) tr => ∃ s, bounded (.ok (.ok .fuelExhausted, tr, s))
  | .done (.ok (.ub r)) tr => bounded (.error (r, tr))
  | .done (.ok (.ret e)) tr => ∃ s, bounded (.ok (.ok (.ret e.vals), tr, s)) ∧ s.mem = e.mem ∧ s.escaped = e.escaped

/-- Each reported path of the scripted tree with assembly is a path of
`Gpu.asmRunAt` at the world's oracle and calls, and follows the script. -/
theorem worldAsmTree_admitted (read : ReadAnswer W) (readAsm : ReadAsm W) (oracle : Core.AsmOracle Nat)
    (mod : Module CoreGpu) (f : Func CoreGpu) (args : HVector toType (f.params.map (·.2))) (fuel : Nat)
    (script : List W) {p : WorldPath AsmActs (RunEnd mod)}
    (h : (worldAsmTree read readAsm oracle mod f args fuel script).toSet (.ok p)) :
    p.Traced mod ((letI := asmWorldRun mod.layout.entry memName mod.runItems oracle
        f.run (m := Core.AsmMachine Nat (unitsOf mod.layout.entry)) mod args fuel).run
          (TraceState.init (RunItems.start CoreGpu mod.layout.entry memName mod.runItems))) ∧
      p.Follows (AsmFits read readAsm) script := by
  letI := (asmWorldRun mod.layout.entry memName mod.runItems oracle).toDialectDenote
  letI := (asmWorldRun mod.layout.entry memName mod.runItems oracle).toDialectExtCall
  letI := asmScriptDenote (W := W) mod.layout.entry memName mod.runItems readAsm oracle
  letI : DialectExtCall CoreGpu (AsmScripted (W := W) (unitsOf mod.layout.entry)) :=
    ⟨asmScriptCall mod.layout.entry memName read⟩
  let initial : Script.State AsmActs (TraceState Nat (unitsOf mod.layout.entry)) W :=
    ⟨TraceState.init (RunItems.start CoreGpu mod.layout.entry memName mod.runItems), script, []⟩
  have sim := Script.Sound.run (asmScriptRules mod.layout.entry memName mod.runItems read readAsm oracle)
    mod f args fuel
  change ((f.run (m := AsmScripted (W := W) _) mod args fuel).run.run initial).bind _ |>.toSet (.ok p) at h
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
        simp only [worldEnd, Script.packResult, worldEndParts]
        split
        · exact ⟨trivial, trivial⟩
        · rename_i hrest
          have empty : out.remaining = [] := by simpa using hrest
          refine ⟨by simpa [WorldPath.Traced, hrec.revActs, initial] using ht, ?_⟩
          simpa [WorldPath.Follows, hrec.revActs, initial, empty] using hrec.consumed
    | ok x =>
      obtain ⟨tr, hrec, ht⟩ := hy
      rcases x with (e | (vs | _)) <;> simp only [worldEnd, Script.packResult, worldEndParts] <;> split
      all_goals first
        | exact ⟨trivial, trivial⟩
        | rename_i hrest
          have empty : out.remaining = [] := by simpa using hrest
          refine ⟨⟨out.state, by simpa [hrec.revActs, initial] using ht⟩, ?_⟩
          simpa [WorldPath.Follows, hrec.revActs, initial, empty] using hrec.consumed
        | rename_i hrest
          have empty : out.remaining = [] := by simpa using hrest
          refine ⟨⟨out.state, by simpa [hrec.revActs, initial] using ht, rfl, rfl⟩, ?_⟩
          simpa [WorldPath.Follows, hrec.revActs, initial, empty] using hrec.consumed
  · cases he

end Koan.Gpu
