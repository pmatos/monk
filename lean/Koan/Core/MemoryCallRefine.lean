import Koan.Core.AsmOrdinaryFinite
import Koan.Execution.MemoryFreeReplace
import Koan.Execution.MemoryFiniteReplace

/-!
# Congruence in a core callee

Congruence in the callee for the core dialect is stated over the runs with
memory of its functions, wherever a run names the core's memories. It asks
for no budget for the new callee, in two forms, both when the caller, the
callee and their replacements reach no inline assembly
(`AssemblyFreeReplacement`): the first for every callee of a valid module,
which is the guarantee for the whole core
(`docs/decisions/semantics-m1-memory.md#the-cores-guarantees`), and the
second for a callee that reaches no memory:

* from given memories, for every callee `@g`, whatever its parameter types,
  pointers included, and whatever its new body does to the memories. Every
  core op has finitely many outcomes with memory: each op that touches no
  memory and reads no item of the run runs by its rule in the set monad
  and keeps the memories, and its rule in the set monad is the set of its
  rule in the tree of choices, whose choices of _w_ bits have 2 to the
  power _w_ options. The ops with no tie count by their own rules:
  `alloca`, `fieldAddr`, `globalAddr` and `funcAddr` have one outcome, the loads
  `load`, `loadPtr`
  and `loadFloat` and the stores `store`, `storePtr` and `storeFloat` at
  most one that ends, and `memCopy` and `memSet` at most one that ends for
  each length, of which a poison length chooses one of finitely many. So
  congruence with ops of finitely many outcomes applies
  (pmatos/funk#214, `docs/decisions/semantics-refinement.md#congruence-in-the-callee`);
* with memory, for a callee that reaches no memory in the module where it
  runs, nor in the new one: no function that its run may reach declares a
  memory effect. Its runs then do not depend on the memories, so refinement
  with memory, from the memories a run starts with, is refinement from given
  memories,
  and the form from given memories applies. Like it, this form asks nothing
  of the parameter types of `@g`, pointers included (pmatos/funk#214). Before pmatos/funk#214 it
  asked that `@g` have no pointer parameter, as the human's ruling on pmatos/funk#373
  of 2026-11-13 set it
  (`docs/decisions/semantics-refinement.md#refinement-with-memory`).

The core dialect meets what the general theorems ask:

* the core memory effects come from allocations, ordinary and volatile
  loads and stores, bulk memory operations, pointer/integer conversion and
  inline assembly. A function reaches no memory if its reach contains none
  of those operations and, if anything in that reach picks its callee, no
  function of the table has one;
* each core op that declares no memory effect ignores the memories, since
  it touches none: it is tied, or it is `fieldAddr`, `globalAddr` or `funcAddr`, which
  read an item of the run, not memory, and give their results at once. The ops that touch
  memory declare that they allocate, read or write it, so none is asked;
* the core dialect is lawful in its monotonicity, the refinement of core
  values is reflexive and transitive, and the symbols of a valid module are
  unique.
* until a black box can speak of a tail call (#293), the module's functions
  hold no `byval` or `sret` marker (`copyFree`), so the core does the
  default at their places: a tail call may reach `@g`, a black box, and a
  chain of tail calls gives its results at the places of the function whose
  call began it.

A function other than `@g`, a caller of it or not, is refined by itself in
the new module. Congruence goes through the lawful class, which covers the
functions of valid modules, so it asks for a valid module. As over the runs
in the set monad, it asks nothing of the new body but that, and compares
real behaviours when the new function is valid in the old module's
context: then the new module is valid, and no run of either module has a
stuck path (the section on core functions with memory).
-/

namespace Koan.Core

variable {N : Type} [DecidableEq N] (lay : N → MemLayout)
  (ρ : DialectEffects.Mem CoreDialect → N) (L : RunItems)

variable {M : Module CoreDialect} {f : Func CoreDialect}

/-- Both programs and both compared functions use the ordinary refinement
rule. Other definitions in the module are free to contain assembly. -/
structure AssemblyFreeReplacement (M : Module CoreDialect) (f g : Func CoreDialect) (b : Region CoreDialect) :
    Prop where
  caller : reachesAssembly M.table f = false
  callee : reachesAssembly M.table g = false
  newCaller : reachesAssembly (M.replaceBody g.name b).table (f.replaceBody g.name b) = false
  newCallee : reachesAssembly (M.replaceBody g.name b).table (g.replaceBody g.name b) = false

/-- An entry that reaches no assembly has the same memory runs in the
ordinary and the full interpreter. -/
theorem quiet_memRuns (M : Module CoreDialect) (f : Func CoreDialect)
    (quiet : reachesAssembly M.table f = false) :
    (letI := ordinaryMemory; f.memRuns lay ρ L M) = f.memRuns lay ρ L M := by
  funext args fuel
  exact ordinary_memRuns_eq lay ρ L M f quiet args fuel

/-- The same holds for runs from supplied memories. -/
theorem quiet_memRunsFrom (M : Module CoreDialect) (f : Func CoreDialect)
    (quiet : reachesAssembly M.table f = false) :
    (letI := ordinaryMemory.denoteAt lay ρ L; f.memRunsFrom (Mem := N) (unit := unitsOf lay) M) =
      (letI := DialectMemDenote.denoteAt (d := CoreDialect) lay ρ L; f.memRunsFrom (Mem := N) (unit := unitsOf lay) M) := by
  funext pair fuel
  unfold Func.memRunsFrom
  rw [ordinary_run_eq lay ρ L M f quiet pair.1 fuel]

/-- Congruence in the callee, with memory, when the caller, `@g` and their
replacements reach no inline assembly: replacing the body of a function
`@g` of a valid core module with one under which `@g`, run in the new module
from given memories, refines `@g` in the old, refines every function of the
module with memory, calls and recursion included, wherever a run names the
core's memories. It asks for no budget, whatever the parameter types of
`@g`, pointers included, and whatever the new body does to the memories:
every core op has finitely many outcomes. -/
theorem replaceBody_isRefinedBy_of_from (hM : M.Valid) {g : Func CoreDialect}
    (hg : g ∈ M.funcs) (b : Region CoreDialect) (quiet : AssemblyFreeReplacement M f g b)
    (hU : ∀ g' ∈ M.funcs, copyFree g' = true)
    (h : letI := DialectMemDenote.denoteAt (d := CoreDialect) lay ρ L;
      g.memRunsFrom (Mem := N) (unit := unitsOf lay) M ⊑
        (g.replaceBody g.name b).memRunsFrom (Mem := N) (unit := unitsOf lay)
          (M.replaceBody g.name b))
    (hf : f ∈ M.funcs) :
    f.memRuns lay ρ L M ⊑ (f.replaceBody g.name b).memRuns lay ρ L (M.replaceBody g.name b) :=
  by
    have old := quiet_memRunsFrom lay ρ L M g quiet.callee
    have new := quiet_memRunsFrom lay ρ L _ _ quiet.newCallee
    rw [← old, ← new] at h
    rw [← quiet_memRuns lay ρ L M f quiet.caller, ← quiet_memRuns lay ρ L _ _ quiet.newCaller]
    letI := ordinaryMemory
    letI := ordinary_lawfulMonotone
    exact (Func.memRuns_replaceBody_isRefinedBy_of_opsFinite lay ρ L ordinary_memHooksMonotone
      (ordinary_memHooksDefaultOn hU) Ty.isRefinedBy_refl
      Ty.isRefinedBy_trans (ordinary_opsFinite lay ρ L) hM hg b h hf).2

/-- Every function of the module other than `@g`, a caller of it or not,
is refined with memory by itself in the module with `@g`'s new body, under
the hypotheses of congruence in the callee from given memories: no budget,
whatever the parameter types of `@g` and whatever its new body does to the
memories. -/
theorem caller_isRefinedBy_of_from (hM : M.Valid) {g : Func CoreDialect}
    (hg : g ∈ M.funcs) (b : Region CoreDialect) (quiet : AssemblyFreeReplacement M f g b)
    (hU : ∀ g' ∈ M.funcs, copyFree g' = true)
    (h : letI := DialectMemDenote.denoteAt (d := CoreDialect) lay ρ L;
      g.memRunsFrom (Mem := N) (unit := unitsOf lay) M ⊑
        (g.replaceBody g.name b).memRunsFrom (Mem := N) (unit := unitsOf lay)
          (M.replaceBody g.name b))
    (hf : f ∈ M.funcs) (hfg : f.name ≠ g.name) :
    f.memRuns lay ρ L M ⊑ f.memRuns lay ρ L (M.replaceBody g.name b) := by
  have := replaceBody_isRefinedBy_of_from lay ρ L hM hg b quiet hU h hf
  change f.memRuns lay ρ L M ⊑
    Func.memRuns lay ρ L _ { f with body := if f.name = g.name then b else f.body } at this
  rwa [ite_eq_right hfg] at this

/-- Congruence in the callee, with memory: replacing the body of a function
`@g` of a valid core module, which reaches no memory, with one under which
`@g`, run with memory in the new module, refines `@g` in the old, and under
which it reaches no memory in the new module, refines every function of the
module with memory, calls and recursion included, wherever a run names the
core's memories. It asks nothing of the parameter types of `@g`, pointers
included: its runs from given memories are its runs with memory, and
every core op has finitely many outcomes. -/
theorem replaceBody_isRefinedBy (hM : M.Valid) {g : Func CoreDialect} (hg : g ∈ M.funcs)
    (b : Region CoreDialect) (quiet : AssemblyFreeReplacement M f g b)
    (hU : ∀ g' ∈ M.funcs, copyFree g' = true) (hold : M.table.ReachesNoMemory g.name)
    (hmem : (M.replaceBody g.name b).table.ReachesNoMemory g.name)
    (h : g.memRuns lay ρ L M ⊑ (g.replaceBody g.name b).memRuns lay ρ L (M.replaceBody g.name b))
    (hf : f ∈ M.funcs) :
    f.memRuns lay ρ L M ⊑ (f.replaceBody g.name b).memRuns lay ρ L (M.replaceBody g.name b) :=
  by
    rw [← quiet_memRuns lay ρ L M g quiet.callee, ← quiet_memRuns lay ρ L _ _ quiet.newCallee] at h
    rw [← quiet_memRuns lay ρ L M f quiet.caller, ← quiet_memRuns lay ρ L _ _ quiet.newCaller]
    letI := ordinaryMemory
    letI := ordinary_lawfulMonotone
    exact Func.memRuns_replaceBody_isRefinedBy_of_opsFinite_memRuns lay ρ L ordinary_memHooksMonotone
      (ordinary_memHooksDefaultOn hU)
      (ordinary_placesIgnoreMemory lay ρ L) Ty.isRefinedBy_refl
      Ty.isRefinedBy_trans (ordinary_opsIgnoreMemory lay ρ L) (ordinary_opsFinite lay ρ L) hM hg b hold hmem h hf

/-- Every function of the module other than `@g`, a caller of it or not,
is refined with memory by itself in the module with `@g`'s new body, under
the hypotheses of congruence in the callee for a callee that touches no
memory. -/
theorem caller_isRefinedBy (hM : M.Valid) {g : Func CoreDialect} (hg : g ∈ M.funcs)
    (b : Region CoreDialect) (quiet : AssemblyFreeReplacement M f g b)
    (hU : ∀ g' ∈ M.funcs, copyFree g' = true) (hold : M.table.ReachesNoMemory g.name)
    (hmem : (M.replaceBody g.name b).table.ReachesNoMemory g.name)
    (h : g.memRuns lay ρ L M ⊑ (g.replaceBody g.name b).memRuns lay ρ L (M.replaceBody g.name b))
    (hf : f ∈ M.funcs) (hfg : f.name ≠ g.name) :
    f.memRuns lay ρ L M ⊑ f.memRuns lay ρ L (M.replaceBody g.name b) := by
  have := replaceBody_isRefinedBy lay ρ L hM hg b quiet hU hold hmem h hf
  change f.memRuns lay ρ L M ⊑
    Func.memRuns lay ρ L _ { f with body := if f.name = g.name then b else f.body } at this
  rwa [ite_eq_right hfg] at this

/-! # Refined arguments -/

/-- Refined arguments, with memory: on arguments that refine others, a
poison by any value, the runs with memory of every function of every core
module from which no inline assembly is reachable refine its runs with memory on those others, calls and recursion
included, wherever a run names the core's memories. -/
theorem args_isRefinedBy (M : Module CoreDialect) (f : Func CoreDialect)
    (quiet : reachesAssembly M.table f = false)
    {a a' : HVector toType (f.params.map (·.2))} (h : a.Forall₂ TyRefinement.IsRefinedBy a') :
    observable (f.memRuns lay ρ L M a) ⊑ observable (f.memRuns lay ρ L M a') :=
  args_isRefinedBy_of_no_reachable_assembly lay ρ L M f quiet h

end Koan.Core
