import Koan.Execution.TraceDialect
import Koan.Execution.MemoryTotal

/-!
# The default hooks in the traced layer

A dialect whose calls do the default at each place of a signature, wherever
a run names its memories (`TraceHooksDefault`), does the default in the
traced layer of marked traces too. The theorems that compare two traced runs
call by call ask this: they pair a callee's ops in the two runs from its
entry, so a hook that ran before them, or between two returns, would have
to be paired as well (#53). A dialect whose ops show no event inherits it
from its semantics with memory.
-/

namespace Koan

open Memory

variable (d : Dialect) [TyDenote d.Ty] [DialectSignature d] [DialectEffects d] [DialectTrace d]

/-- What a call does at the places of a signature is the default in the
traced layer, wherever a run names the dialect's memories: no slot, and each
argument and result as it is. -/
class TraceHooksDefault : Prop where
  traceAt : ∀ {N : Type} [DecidableEq N] (lay : N → MemLayout) (ρ : DialectEffects.Mem d → N)
      (L : RunItems),
    letI := DialectTrace.traceAt (d := d) lay ρ L
    HooksDefault d (TraceM (DialectTrace.Acts d) (TraceState N (unitsOf lay)))

variable {d}

/-- The hooks that do the default in the traced layer do it in the layer of
marked traces, where they show no step. -/
instance TraceHooksDefault.stepAt [h : TraceHooksDefault d] {N : Type} [DecidableEq N]
    (lay : N → MemLayout) (ρ : DialectEffects.Mem d → N) (L : RunItems) :
    @HooksDefault d _ _ (TraceM (Step (DialectTrace.Acts d)) (TraceState N (unitsOf lay))) _
      (DialectTrace.stepAt (d := d) lay ρ L).toDialectDenote :=
  letI := DialectTrace.traceAt (d := d) lay ρ L
  have hd : HooksDefault d (TraceM (DialectTrace.Acts d) (TraceState N (unitsOf lay))) :=
    h.traceAt lay ρ L
  letI := DialectTrace.stepAt (d := d) lay ρ L
  { resultSlot := fun as t =>
      (congrArg (TraceM.mapActs fun a => [Step.act a]) (hd.resultSlot as t)).trans
        (TraceM.mapActs_pure _ _)
    enterArg := fun as t x =>
      (congrArg (TraceM.mapActs fun a => [Step.act a]) (hd.enterArg as t x)).trans
        (TraceM.mapActs_pure _ _)
    leaveResult := fun as t s x =>
      (congrArg (TraceM.mapActs fun a => [Step.act a]) (hd.leaveResult as t s x)).trans
        (TraceM.mapActs_pure _ _) }

/-- What a call does is the default in the traced layer at the places of
each function of `fs`, wherever a run names the dialect's memories: what a
black box needs of a tail call until #293 lets it speak of one. -/
def TraceHooksDefaultOn [DecidableEq d.Ty] (fs : List (Func d)) : Prop :=
  ∀ {N : Type} [DecidableEq N] (lay : N → MemLayout) (ρ : DialectEffects.Mem d → N) (L : RunItems),
    letI := DialectTrace.traceAt (d := d) lay ρ L
    ∀ g ∈ fs, g.HooksDefaultAt (TraceM (DialectTrace.Acts d) (TraceState N (unitsOf lay)))

/-- The hooks that do the default in the traced layer do it at the places of
every function. -/
theorem TraceHooksDefault.on [DecidableEq d.Ty] [h : TraceHooksDefault d] (fs : List (Func d)) :
    TraceHooksDefaultOn fs :=
  fun lay ρ L =>
    letI := DialectTrace.traceAt (d := d) lay ρ L
    fun g _ => (h.traceAt lay ρ L).at g

/-- The hooks do the default at the places of the functions of a list when
they do at those of a list that has them. -/
theorem TraceHooksDefaultOn.mono [DecidableEq d.Ty] {fs fs' : List (Func d)}
    (h : TraceHooksDefaultOn fs) (sub : ∀ g ∈ fs', g ∈ fs) : TraceHooksDefaultOn fs' :=
  fun lay ρ L g hg => h lay ρ L g (sub g hg)

/-- What a call does is the default in the traced layer at the places of
the functions of a module with a body replaced when it is at those of the
module: replacing a body keeps a function's places. -/
theorem TraceHooksDefaultOn.replaceBody [DecidableEq d.Ty] {f : Func d} {M : Module d}
    (h : TraceHooksDefaultOn (f :: M.funcs)) (s : Name) (b : Region d) :
    TraceHooksDefaultOn (f :: M.funcs ++ (M.replaceBody s b).funcs) := fun lay ρ L =>
  letI := DialectTrace.traceAt (d := d) lay ρ L
  have hM : M.HooksDefaultOn _ := fun g hg => h lay ρ L g (List.mem_cons_of_mem _ hg)
  have hM' := hM.replaceBody s b
  fun g hg => by
    simp only [List.cons_append, List.mem_cons, List.mem_append] at hg
    rcases hg with rfl | hg | hg
    · exact h lay ρ L _ List.mem_cons_self
    · exact hM g hg
    · exact hM' g hg

/-- The hooks that do the default in the traced layer at the places of a
function do it in the layer of marked traces there. -/
theorem Func.HooksDefaultAt.stepAt [DecidableEq d.Ty] {N : Type} [DecidableEq N]
    (lay : N → MemLayout) (ρ : DialectEffects.Mem d → N) (L : RunItems) {g : Func d}
    (h : letI := DialectTrace.traceAt (d := d) lay ρ L
      g.HooksDefaultAt (TraceM (DialectTrace.Acts d) (TraceState N (unitsOf lay)))) :
    letI := DialectTrace.stepAt (d := d) lay ρ L
    g.HooksDefaultAt (TraceM (Step (DialectTrace.Acts d)) (TraceState N (unitsOf lay))) :=
  letI := DialectTrace.traceAt (d := d) lay ρ L
  letI := DialectTrace.stepAt (d := d) lay ρ L
  { resultSlot := fun as ha t =>
      (congrArg (TraceM.mapActs fun a => [Step.act a]) (h.resultSlot as ha t)).trans
        (TraceM.mapActs_pure _ _)
    enterArg := fun as ha t x =>
      (congrArg (TraceM.mapActs fun a => [Step.act a]) (h.enterArg as ha t x)).trans
        (TraceM.mapActs_pure _ _)
    leaveResult := fun as ha t s x =>
      (congrArg (TraceM.mapActs fun a => [Step.act a]) (h.leaveResult as ha t s x)).trans
        (TraceM.mapActs_pure _ _) }

/-- The hooks that do the default in the traced layer at the places of the
functions of a list do it in the layer of marked traces there. -/
theorem TraceHooksDefaultOn.stepAt [DecidableEq d.Ty] {fs : List (Func d)}
    (h : TraceHooksDefaultOn fs) {N : Type} [DecidableEq N]
    (lay : N → MemLayout) (ρ : DialectEffects.Mem d → N) (L : RunItems) :
    letI := DialectTrace.stepAt (d := d) lay ρ L
    ∀ g ∈ fs, g.HooksDefaultAt (TraceM (Step (DialectTrace.Acts d)) (TraceState N (unitsOf lay))) :=
  fun g hg => Func.HooksDefaultAt.stepAt lay ρ L (h lay ρ L g hg)

/-- A dialect whose ops show no event does the default in the traced layer
when it does with memory. -/
theorem TraceHooksDefault.of_liftsMem [DecidableEq d.Ty] [DialectCall d] [DialectMemDenote d]
    [LiftsMem d] (hd : MemHooksDefault d) : TraceHooksDefault d where
  traceAt lay ρ L := by
    letI := DialectMemDenote.denoteAt (d := d) lay ρ L
    letI := DialectTrace.traceAt (d := d) lay ρ L
    have hl := LiftsMem.lifts (d := d) lay ρ L
    have h := hd lay ρ L
    exact ⟨fun as t => by rw [← hl.resultSlot, h.resultSlot]; exact MonadMorphism.map_pure _ _,
      fun as t x => by rw [← hl.enterArg, h.enterArg]; exact MonadMorphism.map_pure _ _,
      fun as t s x => by rw [← hl.leaveResult, h.leaveResult]; exact MonadMorphism.map_pure _ _⟩

end Koan
