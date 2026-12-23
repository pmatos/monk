import KoanTest.RefineCalls

/-!
Congruence in the callee, with memory, for a callee given its own body:
`@odd`, in the mutual recursion of `@even` and `@odd`
(`KoanTest.RefineCalls` has the other instances), and the axioms of the
proofs of both files.
-/

namespace KoanTest

open Koan Core Example

variable {N : Type} [DecidableEq N] (lay : N → MemLayout)
  (ρ : DialectEffects.Mem CoreDialect → N) (L : RunItems)

/-- Replacing `@odd`'s body with itself leaves the module as it was. -/
theorem recModule_replace_odd : recModule.replaceBody oddFn.name oddFn.body = recModule := by
  simp [Module.replaceBody, Item.replaceBody, recModule, Func.replaceBody, factFn, evenFn, oddFn,
    parityFn]

/-- `@odd` with its own body refines `@odd` with memory. -/
theorem odd_self_isRefinedBy :
    oddFn.memRuns lay ρ L recModule ⊑
      (oddFn.replaceBody oddFn.name oddFn.body).memRuns lay ρ L
        (recModule.replaceBody oddFn.name oddFn.body) := by
  rw [recModule_replace_odd]
  show oddFn.memRuns lay ρ L recModule ⊑
    Func.memRuns lay ρ L recModule
      { oddFn with body := if oddFn.name = oddFn.name then oddFn.body else oddFn.body }
  rw [ite_self]
  exact Core.funcRuns_isRefinedBy_refl _

/-- So `@even`, which calls `@odd`, which calls it back, is refined with
memory by itself. -/
theorem even_replace_isRefinedBy :
    evenFn.memRuns lay ρ L recModule ⊑
      evenFn.memRuns lay ρ L (recModule.replaceBody oddFn.name oddFn.body) :=
  Core.caller_isRefinedBy lay ρ L recModule_valid (g := oddFn) (by simp [recModule, Module.funcs])
    oddFn.body (scalarReplacement (by decide +kernel) (by decide +kernel)
      (by simp [recModule, Module.funcs]) (by simp [recModule, Module.funcs])) (by decide +kernel)
    (reachesNoMemory_of_all _ (by decide +kernel)) (reachesNoMemory_of_all _ (by decide +kernel))
    (odd_self_isRefinedBy lay ρ L)
    (by simp [recModule, Module.funcs]) (by decide)

/-! # Axioms

The steps of a run, the engine and its two inductions, the general
theorems, their core instances and the tests above. -/

/-- info: 'Koan.Func.stepPath_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Koan.Func.stepPath_iff

/-- info: 'Koan.Func.runOps_exhausted_down' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Koan.Func.runOps_exhausted_down

/-- info: 'Koan.Env.IsRefinedBy.operands' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Koan.Env.IsRefinedBy.operands

/-- info: 'Koan.Func.enter_isRefinedBy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Koan.Func.enter_isRefinedBy

/-- info: 'Koan.Env.IsRefinedBy.jump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Koan.Env.IsRefinedBy.jump

/-- info: 'Koan.Func.call_cont' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Koan.Func.call_cont

/-- info: 'Koan.BlackBox.allowed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Koan.BlackBox.allowed

/-- info: 'Koan.Func.runOps_allowed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Koan.Func.runOps_allowed

/-- info: 'Koan.BlackBox.allowedBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Koan.BlackBox.allowedBelow

/-- info: 'Koan.Func.runOps_allowedBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Koan.Func.runOps_allowedBelow

/-- info: 'Koan.Func.runs_isRefinedBy_of_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Koan.Func.runs_isRefinedBy_of_calls

/-- info: 'Koan.Func.runs_args_isRefinedBy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Koan.Func.runs_args_isRefinedBy

/-- info: 'Koan.Func.runs_exhausted_down' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Koan.Func.runs_exhausted_down

/-- info: 'Koan.exists_common_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Koan.exists_common_bound

/-- info: 'Koan.Module.valid_replaceBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Koan.Module.valid_replaceBody

/-- info: 'Koan.Func.runs_replaceBody_isRefinedBy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Koan.Func.runs_replaceBody_isRefinedBy

/-- info: 'Koan.Func.memRunsFrom_isRefinedBy_of_memRuns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Koan.Func.memRunsFrom_isRefinedBy_of_memRuns

/-- info: 'Koan.Func.memRuns_replaceBody_isRefinedBy_of_memRuns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Koan.Func.memRuns_replaceBody_isRefinedBy_of_memRuns

/--
info: 'Koan.Func.memRuns_replaceBody_isRefinedBy_of_opsFinite_memRuns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Koan.Func.memRuns_replaceBody_isRefinedBy_of_opsFinite_memRuns

/-- info: 'Koan.Core.Op.monotone_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Koan.Core.Op.monotone_all

/-- info: 'Koan.Core.args_isRefinedBy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Koan.Core.args_isRefinedBy

/-- info: 'Koan.Core.replaceBody_isRefinedBy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Koan.Core.replaceBody_isRefinedBy

/-- info: 'Koan.Core.caller_isRefinedBy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Koan.Core.caller_isRefinedBy

/-- info: 'KoanTest.fact_args' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KoanTest.fact_args

/-- info: 'KoanTest.even_args' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KoanTest.even_args

/-- info: 'KoanTest.g_ub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KoanTest.g_ub

/-- info: 'KoanTest.ubModule'_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KoanTest.ubModule'_valid

/-- info: 'KoanTest.g_isRefinedBy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KoanTest.g_isRefinedBy

/-- info: 'KoanTest.count_isRefinedBy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KoanTest.count_isRefinedBy

/-- info: 'KoanTest.ubModule_isRefinedBy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KoanTest.ubModule_isRefinedBy

/-- info: 'KoanTest.even_replace_isRefinedBy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KoanTest.even_replace_isRefinedBy

end KoanTest
