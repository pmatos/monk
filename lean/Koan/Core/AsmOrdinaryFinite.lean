import Koan.Core.AsmOrdinaryRefine
import Koan.Core.MemoryRuns
import Koan.Core.TreeRules
import Koan.Execution.MemoryFreeReplace
import Koan.Execution.MemoryFiniteReplace

/-! The finite ordinary memory rules used for the refinement of an entry
whose transitive callees contain no assembly. -/

namespace Koan.Core

/-- A core op that touches no memory, every core op but `alloca`, the
loads and stores, `load`, `store`, `loadPtr`, `storePtr`, `loadFloat` and
`storeFloat`, `memCopy`, `memSet`, `ptrExpose`, `ptrFromInt` and
`asmBlock`, and that is not a volatile access, declares no memory effect. -/
theorem Op.effects_touchesNoMemory (op : Op) (hm : op.touchesMemory = false) (quiet : op.isVolatile = false) :
    (Koan.effects (d := CoreDialect) op).TouchesNoMemory := fun _ => by
  cases op with
  | alloca | load | store | loadPtr | storePtr | loadFloat | storeFloat | memCopy | memSet
  | ptrExpose | ptrFromInt | asmBlock => cases hm
  | volatileLoad | volatileStore => cases quiet
  | _ => exact ⟨nofun, nofun, nofun⟩

/-- A core op that declares no memory effect touches no memory: `alloca`
declares that it allocates in the memory of its result, each load that it
reads the memory of its pointer, each store that it writes it, and
`memCopy` that it reads it, `memSet` that it writes it, and `ptrExpose`
and `ptrFromInt` that they read it. -/
theorem Op.touchesMemory_false {op : Op} (plain : op.isAssembly = false) (h : (Koan.effects (d := CoreDialect) op).TouchesNoMemory) :
    op.touchesMemory = false := by
  cases op with
  | alloca _ _ _ _ n => exact ((h n).2.2 (List.mem_singleton_self n)).elim
  | load _ _ _ n => exact ((h n).1 (List.mem_singleton_self n)).elim
  | store _ _ _ n | storePtr _ _ _ n | storeFloat _ _ _ _ n | memSet _ _ _ n =>
    exact ((h n).2.1 (List.mem_singleton_self n)).elim
  | loadPtr _ _ _ n | loadFloat _ _ _ _ n | memCopy _ _ _ n | ptrExpose n _ | ptrFromInt n _ =>
    exact ((h n).1 (List.mem_singleton_self n)).elim
  | asmBlock => cases plain
  | _ => rfl

/-- A function of a core table reaches no memory when no function that its
run may reach, itself included, has an operation that uses world-free
memory or a volatile access, and, when one of them picks its callee, no function
of the table has one. Every operation in that reach declares no memory effect. -/
theorem reachesNoMemory {t : SymbolTable CoreDialect} {s : Name}
    (h : ∀ g ∈ t.reach [s] [], ∀ f, t.func? g = some f → copyFree f = true ∧ ∀ o ∈ f.allOps,
      o.op.touchesMemory = false ∧ o.op.isVolatile = false)
    (picked : (∃ g ∈ t.reach [s] [], ∃ f, t.func? g = some f ∧ ∃ o ∈ f.allOps, o.picks = true) →
      ∀ g f, t.func? g = some f → copyFree f = true ∧
        ∀ o ∈ f.allOps, o.op.touchesMemory = false ∧ o.op.isVolatile = false) :
    t.ReachesNoMemory s :=
  ⟨fun g hg f hf => ⟨fun o ho =>
      Op.effects_touchesNoMemory o.op ((h g hg f hf).2 o ho).1 ((h g hg f hf).2 o ho).2, by
      rw [signatureEffects_of_copyFree (h g hg f hf).1]
      exact Effects.TouchesNoMemory_empty⟩,
    fun hp g f hf => ⟨fun o ho =>
      Op.effects_touchesNoMemory o.op ((picked hp g f hf).2 o ho).1 ((picked hp g f hf).2 o ho).2,
      by
        rw [signatureEffects_of_copyFree (picked hp g f hf).1]
        exact Effects.TouchesNoMemory_empty⟩⟩

/-- A function of a core table reaches no memory when no function of the
table has an operation that uses world-free memory or a volatile access. -/
theorem reachesNoMemory_of_all {t : SymbolTable CoreDialect} (s : Name)
    (h : ∀ f ∈ t.funcs, copyFree f = true ∧
      ∀ o ∈ f.allOps, o.op.touchesMemory = false ∧ o.op.isVolatile = false) :
    t.ReachesNoMemory s :=
  reachesNoMemory (fun _ _ f hf => h f (List.mem_of_find?_eq_some hf))
    (fun _ _ f hf => h f (List.mem_of_find?_eq_some hf))

variable {N : Type} [DecidableEq N] (lay : N → MemLayout)
  (ρ : DialectEffects.Mem CoreDialect → N) (L : RunItems)

/-- Each core op ignores the memories where it declares no memory effect,
at every layout and naming: it runs by its rule in the set monad and keeps
the memories, or, for `fieldAddr`, `globalAddr` and `funcAddr`, gives its result at
once and keeps them. -/
theorem ordinary_opsIgnoreMemory :
    letI := ordinaryMemory.denoteAt lay ρ L
    OpsIgnoreMemory CoreDialect N (unitsOf lay) := by
  refine ⟨fun op own h => ?_, fun op hc _ ok args => ?_⟩
  case refine_2 =>
    rcases (Op.picked_iff op).1 hc with ⟨ts, rs, rfl⟩ | ⟨ts, rfl⟩ <;> cases args with
    | cons p xs =>
      first
        | erw [indirect_pick_lift lay ρ L ts rs ok p xs]
        | erw [tail_pick_lift lay ρ L ts ok p xs]
      exact IgnoresMemory.lift _
  by_cases plain : op.isAssembly = false
  · have step := op.ordinary_liftsSetM
    cases hi : op.readsItems with
    | false =>
      letI := ordinaryMemory
      exact OwnRuleHas.ofLifts (step (Op.touchesMemory_false plain h) hi) lay ρ L
        (P := IgnoresMemory) IgnoresMemory.lift
    | true =>
      cases op <;> try cases hi <;> try exact (Op.notPicked_of_own own rfl).elim
      · exact fieldAddr_ignoresMemory _ _ _ _ lay ρ L
      · exact globalAddr_ignoresMemory _ _ lay ρ L
      · exact funcAddr_ignoresMemory _ _ lay ρ L
  · cases op <;> try exact (plain rfl).elim
    intro _
    exact ⟨fun _ => ⟨fun _ _ h => h.elim, fun _ _ _ h => h.elim⟩, fun h => nomatch h⟩

variable {M : Module CoreDialect} {f : Func CoreDialect}

/-- Each core op that runs by its own rule has finitely many outcomes with
memory, at every layout and naming. An op that touches no memory and reads
no item of the run runs by its rule in the set monad and keeps the
memories, and its rule in the set monad is the set of its rule in the tree
of choices, whose choices of bits have finitely many options. `alloca`, the
loads and stores, `fieldAddr`, `globalAddr`, `funcAddr`, `memCopy`, `memSet`,
`ptrExpose` and `ptrFromInt` have finitely many by their own rules. -/
theorem ordinary_opsFinite :
    letI := ordinaryMemory.denoteAt lay ρ L
    OpsFinite CoreDialect N (unitsOf lay) := by
  refine ⟨fun op own args => ?_, fun op hc ok args => ?_,
    letI := ordinaryMemory.denoteAt lay ρ L
    by exact Core.memHooksFinite lay ρ L⟩
  case refine_2 =>
    rcases (Op.picked_iff op).1 hc with ⟨ts, rs, rfl⟩ | ⟨ts, rfl⟩ <;> cases args with
    | cons p xs =>
      first
        | erw [indirect_pick_lift lay ρ L ts rs ok p xs]
        | erw [tail_pick_lift lay ρ L ts ok p xs]
      exact FinitelyMany.lift (indirectSet_finite (L.placeFunctions ρ) ok p)
  cases hmem : op.touchesMemory with
  | true =>
    cases op <;> try cases hmem
    · exact ⟨fun _ => alloca_finitelyMany _ _ _ _ _ lay ρ L args, fun h => nomatch h⟩
    · exact ⟨fun _ => load_finitelyMany _ _ _ _ lay ρ L args, fun h => nomatch h⟩
    · exact ⟨fun _ => store_finitelyMany _ _ _ _ lay ρ L args, fun h => nomatch h⟩
    · exact ⟨fun _ => loadPtr_finitelyMany _ _ _ _ lay ρ L args, fun h => nomatch h⟩
    · exact ⟨fun _ => storePtr_finitelyMany _ _ _ _ lay ρ L args, fun h => nomatch h⟩
    · exact ⟨fun _ => loadFloat_finitelyMany _ _ _ _ _ lay ρ L args, fun h => nomatch h⟩
    · exact ⟨fun _ => storeFloat_finitelyMany _ _ _ _ _ lay ρ L args, fun h => nomatch h⟩
    · exact ⟨fun _ => memCopy_finitelyMany _ _ _ _ lay ρ L args, fun h => nomatch h⟩
    · exact ⟨fun _ => memSet_finitelyMany _ _ _ _ lay ρ L args, fun h => nomatch h⟩
    · exact ⟨fun _ => ptrExpose_finitelyMany _ _ lay ρ L args, fun h => nomatch h⟩
    · exact ⟨fun _ => ptrFromInt_finitelyMany _ _ lay ρ L args, fun h => nomatch h⟩
    · exact ⟨fun _ _ => ⟨[], fun _ h => h.elim⟩, fun h => nomatch h⟩
  | false => ?_
  cases hi : op.readsItems with
  | true =>
    cases op <;> try cases hi <;> try exact (Op.notPicked_of_own own rfl).elim
    · exact ⟨fun _ => fieldAddr_finitelyMany _ _ _ _ lay ρ L args, fun h => nomatch h⟩
    · exact ⟨fun _ => globalAddr_finitelyMany _ _ lay ρ L args, fun h => nomatch h⟩
    · exact ⟨fun _ => funcAddr_finitelyMany _ _ lay ρ L args, fun h => nomatch h⟩
  | false => ?_
  have hm := denoteIn_mapsDenote (ChoiceTree.toSetMorphism (ε := Op)) ChoiceTree.toSet_keeps
    (fun op => .noOutcome op) (fun _ _ => False) fun _ => rfl
  rw [(Op.ordinary_liftsSetM op hmem hi lay ρ L args).1, (Op.ordinary_liftsSetM op hmem hi lay ρ L args).2.1]
  refine ⟨fun _ => FinitelyMany.lift ?_, fun _ => FinitelyMany.lift ?_⟩
  · rw [← hm.denote op args]
    exact ChoiceTree.toSet_finitelyMany _
  · rw [← hm.exit op args]
    exact ChoiceTree.toSet_finitelyMany _


end Koan.Core
