import Koan.Core.MemoryCallRefine
import Koan.Core.AsmOrdinaryFinite
import Koan.Core.VolatileDispatch
import Koan.Execution.TraceMemPaths
import Koan.Core.ExtCallRule
import Koan.Core.Observe
import Koan.Execution.TraceRefine
import Koan.Execution.TraceDiverge
import Koan.Execution.TraceReplaceDiverge
import Koan.Execution.TraceLiftFrom
import Koan.Execution.TraceHooksLift

/-!
# The core's traced runs

Ordinary ops lift their rules with memory. A volatile load or store checks
its address and runs the corresponding world request. A call to a declaration runs
`Core.traceExtCall`: the world sees the call and its reachable allocations,
then supplies its reply and memory actions. Refinement uses the run's names
for memories to compare the two lists of escaped allocations at each call.
A guard selects a matching source path on which those lists agree in order
and volatile stores agree on the grants from their stored values.
Replacing a callee compares its old and new traced runs on identical
arguments and identical traced states, including what escaped before entry.
A call runs its `byval` and `sret` copies by lifting their rules with
memory, so the traced laws follow from those with memory. Until a black box
can speak of a tail call (#293), replacing a callee asks that the module's
functions hold no such marker.
These traces use the core's ordinary projection, in which inline assembly
has no computation; the matching-access law covers assembly sites.
-/

namespace Koan

/-- Fixed-alphabet external traces use the ordinary projection. Assembly
uses its own typed ordered answer (`Core.traceAsm`), and an entry that
cannot reach it has this same projection. -/
local instance : DialectMemDenote CoreDialect := Core.ordinaryMemory

/-- The core lifts ordinary ops and runs its volatile accesses and external calls in the world. -/
instance Core.instDialectTrace : DialectTrace CoreDialect where
  Event := Core.Event
  Answer := Core.Reply × List WorldAct
  IsRefinedBy := Core.Event.IsRefinedBy
  traceAt lay ρ L :=
    letI := DialectMemDenote.denoteAt (d := CoreDialect) lay ρ L
    { denote op args := match op.volatileStep? lay ρ args with
        | some access => Core.VolatileStep.run access
        | none => TraceM.liftMem (DialectDenote.denote op args)
      exit op args := TraceM.liftMem (DialectDenote.exit op args)
      pick op ok args := TraceM.liftMem (DialectDenote.pick op ok args)
      resultSlot as t := TraceM.liftMem (DialectDenote.resultSlot as t)
      enterArg as t x := TraceM.liftMem (DialectDenote.enterArg as t x)
      leaveResult as t slot x := TraceM.liftMem (DialectDenote.leaveResult as t slot x)
      extCall := Core.traceExtCall ρ }

/-- A call of the core runs its `byval` and `sret` copies in the traced
layer by lifting their rules with memory. -/
theorem Core.traceHooksLift : TraceHooksLift CoreDialect := fun lay ρ L => by
  letI := DialectMemDenote.denoteAt (d := CoreDialect) lay ρ L
  letI := DialectTrace.traceAt (d := CoreDialect) lay ρ L
  exact ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- The core's traced hooks meet the laws that the traced theorems ask: its
copies show nothing, have finitely many outcomes and are monotone. -/
theorem Core.traceHooksLaws : TraceHooksLaws CoreDialect :=
  TraceHooksLaws.ofLift Core.traceHooksLift ordinary_memHooksMonotone fun lay ρ L => Core.memHooksFinite lay ρ L

/-- The core does the default in the traced layer at the places of functions
with no `byval` or `sret` marker. -/
theorem Core.traceHooksDefaultOn {fs : List (Func CoreDialect)}
    (h : ∀ g ∈ fs, copyFree g = true) : TraceHooksDefaultOn fs :=
  TraceHooksDefaultOn.ofLift Core.traceHooksLift (ordinary_memHooksDefaultOn h)

/-- Two calls give allocations the same handles after reaching from the
arguments and earlier escapes. Handles are positions, so order matters. -/
def ExtAgree.escaped {d : Dialect} [TyDenote d.Ty] [TyRefinement d.Ty] [TyPointers d.Ty]
    {N : Type} [DecidableEq N] {w : N → Nat} (names : Nat → N) :
    CallInputRel d (TraceState N w) := fun args s args' s' =>
  (s.escapeCall names (HasPtrs.ptrs args)).escaped = (s'.escapeCall names (HasPtrs.ptrs args')).escaped

/-- The world's default answer to a core event: no results and no actions. -/
instance Core.instInhabitedAnswer : Inhabited (DialectTrace.Answer CoreDialect) := ⟨([], [])⟩

namespace Core

variable {M : Module CoreDialect} {f : Func CoreDialect} {N : Type} [DecidableEq N]
  (lay : N → MemLayout) (ρ : DialectEffects.Mem CoreDialect → N) (L : RunItems) (μ : Nat → N)

/-- The extra agreement of a core call or operation. -/
def traceAgree : TraceAgree CoreDialect (TraceState N (unitsOf lay)) where
  external := ExtAgree.escaped ρ
  operation op := op.volatileAgree ρ

/-- Each ordinary core operation lifts its memory rule into the trace. -/
theorem opLiftsMem (op : Op) (h : op.isVolatile = false) : OpLiftsMem (d := CoreDialect) lay ρ L op := by
  intro args
  cases op <;> first | exact ⟨rfl, rfl, fun _ => rfl⟩ | cases h

/-- An operation with a world-free stand-in contributes no path to the
silent correspondence. Every other operation lifts its ordinary memory rule. -/
theorem opFollowsMem (op : Op) : OpFollowsMem (d := CoreDialect) lay ρ L op := by
  cases quiet : op.isVolatile
  · exact (opLiftsMem lay ρ L op quiet).follows lay ρ L
  · intro args
    cases op <;> try cases quiet
    all_goals exact ⟨MemoryTrace.FollowsMem.standIn volatileAccessUB (.inr rfl) _,
      MemoryTrace.FollowsMem.liftMem _, fun _ => MemoryTrace.FollowsMem.liftMem _⟩

/-- The two access rules and ordinary operations are monotone under the
agreement for their own operands. -/
theorem traceOpMonotone (op : Op) (hc : callee? (d := CoreDialect) op = none) :
    letI := DialectTrace.traceAt (d := CoreDialect) lay ρ L
    OpTraceMonotone (B := DialectTrace.Acts CoreDialect) (σ := TraceState N (unitsOf lay))
      op (op.volatileAgree ρ) := by
  cases quiet : op.isVolatile
  · have hm := OpTraceMonotone.ofLift lay ρ L (opLiftsMem lay ρ L op quiet) (op.ordinaryMonotone hc lay ρ L)
    intro xs ys h
    exact ⟨fun ht s t hs _ => (hm xs ys h).1 ht s t hs trivial, (hm xs ys h).2⟩
  · cases op <;> try cases quiet
    case volatileLoad.refl o t a n =>
      intro xs ys h
      cases xs with | cons p xs =>
        cases xs
        cases ys with | cons q ys =>
          cases ys
          cases h with | intro hp _ =>
            exact ⟨fun _ s s' hs _ => volatileLoadStep_isRefinedBy lay ρ n t a hp s s' hs, fun h => nomatch h⟩
    case volatileStore.refl o t a n =>
      intro xs ys h
      cases xs with | cons v xs =>
        cases xs with | cons p xs =>
          cases xs
          cases ys with | cons u ys =>
            cases ys with | cons q ys =>
              cases ys
              cases h with | intro hv h =>
                cases h with | intro hp _ =>
                  exact ⟨fun _ _ _ hs hgr => volatileStoreStep_isRefinedBy lay ρ n (t := t) hv a hp hs hgr,
                    fun h => nomatch h⟩

theorem traceOpsMonotone (g : Func CoreDialect) :
    letI := DialectTrace.traceAt (d := CoreDialect) lay ρ L
    g.TraceOpsMonotone (DialectTrace.Acts CoreDialect) (TraceState N (unitsOf lay)) (traceAgree lay ρ) :=
  fun _ _ o _ => ⟨traceOpMonotone lay ρ L o.op, fun _ g _ _ _ ha _ _ hs hesc =>
    traceExtCall_isRefinedBy ρ (HVector.toDVals_isRefinedBy ha) hs hesc g _,
    fun hc => ⟨OpTracePickMonotone.ofLift lay ρ L (opLiftsMem lay ρ L o.op (Op.isVolatile_of_picked o.op hc))
      (o.op.ordinaryPickMonotone hc lay ρ L), fun _ g _ _ ha _ _ hs hesc =>
        traceExtCall_isRefinedBy ρ (HVector.toDVals_isRefinedBy ha) hs hesc g _⟩⟩

/-- The core world always has an answer and every successful reply can
supply the checked result bindings of the call. -/
theorem extCall_progress :
    letI := DialectTrace.traceAt (d := CoreDialect) lay ρ L
    ExtTraceProgress CoreDialect (DialectTrace.Acts CoreDialect) (TraceState N (unitsOf lay)) := by
  letI := DialectTrace.traceAt (d := CoreDialect) lay ρ L
  constructor
  · intro g args rs s
    obtain ⟨vs, tr, s', h⟩ := traceExtCall_exists ρ g args rs s
    exact ⟨_, h⟩
  · intro _ _ _ _ _ _ _ h
    exact traceExtCall_types ρ h

/-- At fixed world answers every op, including a declaration call, has
finitely many outcomes. -/
theorem opsTraceFinite :
    letI := DialectTrace.traceAt (d := CoreDialect) lay ρ L
    OpsTraceFinite CoreDialect (DialectTrace.Event CoreDialect) (DialectTrace.Answer CoreDialect)
      (TraceState N (unitsOf lay)) :=
  by
    letI := DialectMemDenote.denoteAt (d := CoreDialect) lay ρ L
    letI := DialectTrace.traceAt (d := CoreDialect) lay ρ L
    have hm := ordinary_opsFinite lay ρ L
    refine ⟨fun op hc args => ⟨fun hT => ?_, fun hT => ?_⟩, traceExtCall_finite ρ,
      fun op hop ok args => ?_⟩
    · cases quiet : op.isVolatile
      · rw [← (opLiftsMem lay ρ L op quiet args).1]
        exact FinitelyMany.liftMem ((hm.1 op hc args).1 hT)
      · cases op <;> try cases quiet
        case volatileLoad.refl => cases args with | cons p rest => cases rest; exact VolatileStep.finite _
        case volatileStore.refl => cases args with | cons v rest =>
                                cases rest with | cons p rest => cases rest; exact VolatileStep.finite _
    · exact FinitelyMany.liftMem ((hm.1 op hc args).2 hT)
    · rw [← (opLiftsMem lay ρ L op (Op.isVolatile_of_picked op hop) args).2.2 ok]
      exact FinitelyMany.liftMem (hm.2.1 op hop ok args)

/-- Refined arguments give refining observable runs when the entry guard
can keep the two calls' escaped lists equal at each declaration and at each
volatile store, whose stored values must grant the same handles. -/
theorem trace_args_isRefinedBy (M : Module CoreDialect) (f : Func CoreDialect)
    {a a' : HVector toType (f.params.map (·.2))} (h : a.Forall₂ TyRefinement.IsRefinedBy a')
    (entry : letI := DialectTrace.stepAt (d := CoreDialect) lay ρ L
      let s := TraceState.init (RunItems.start CoreDialect lay ρ L)
      f.GuardedEntry (DialectTrace.Acts CoreDialect) (traceAgree lay ρ) M M
        a.toDVals s a'.toDVals s) :
    traceObservable (f.observedRuns lay ρ L μ M a) ⊑
      traceObservable (f.observedRuns lay ρ L μ M a') :=
  Func.traceRuns_isRefinedBy_of_traceRunsFrom lay ρ L μ _ Ty.isRefinedBy_trans
    (Func.traceRunsFrom_isRefinedBy_of_args lay ρ L Core.traceHooksLaws (opsTraceFinite lay ρ L)
      (fun g _ => traceOpsMonotone lay ρ L g) (traceOpsMonotone lay ρ L f)
      h (TraceState.isRefinedBy_refl _) entry)

/-- The guarded refined-argument theorem at every world. -/
theorem trace_args_isRefinedBy_world (M : Module CoreDialect) (f : Func CoreDialect)
    {a a' : HVector toType (f.params.map (·.2))} (h : a.Forall₂ TyRefinement.IsRefinedBy a')
    (entry : letI := DialectTrace.stepAt (d := CoreDialect) lay ρ L
      let s := TraceState.init (RunItems.start CoreDialect lay ρ L)
      f.GuardedEntry (DialectTrace.Acts CoreDialect) (traceAgree lay ρ) M M
        a.toDVals s a'.toDVals s) :
    ∀ w t, (traceObservable (f.observedRuns lay ρ L μ M a')).atWorld w t →
      ∃ s, traceObservable (f.observedRuns lay ρ L μ M a) s ∧ s ⊑ t :=
  TBehaviour.isRefinedBy_iff_world.1 (trace_args_isRefinedBy lay ρ L μ M f h entry)

/-- Replacing a callee preserves guarded callers when the new callee refines
the old at each identical argument vector and traced state. -/
theorem trace_replaceBody_isRefinedBy_of_from (hM : M.Valid)
    {g : Func CoreDialect} (hg : g ∈ M.funcs) (b : Region CoreDialect)
    (hU : ∀ g' ∈ M.funcs, copyFree g' = true)
    (h : g.traceRunsFrom lay ρ L M ⊑
      (g.replaceBody g.name b).traceRunsFrom lay ρ L (M.replaceBody g.name b))
    (hf : f ∈ M.funcs)
    (entries : letI := DialectTrace.stepAt (d := CoreDialect) lay ρ L
      ∀ a : HVector toType (f.params.map (·.2)), f.name ≠ g.name →
        let s := TraceState.init (RunItems.start CoreDialect lay ρ L)
        f.GuardedEntry (DialectTrace.Acts CoreDialect) (traceAgree lay ρ) M
          (M.replaceBody g.name b) a.toDVals s a.toDVals s
          (fun callee v t v' t' => callee.GuardedEntry (DialectTrace.Acts CoreDialect)
            (traceAgree lay ρ) M M v t v' t')) :
    f.observedRuns lay ρ L μ M ⊑
      (f.replaceBody g.name b).observedRuns lay ρ L μ (M.replaceBody g.name b) :=
  Func.traceRuns_replaceBody_isRefinedBy lay ρ L μ _ Core.traceHooksLaws
    (opsTraceFinite lay ρ L) (fun g _ => traceOpsMonotone lay ρ L g) Ty.isRefinedBy_refl
    Ty.isRefinedBy_trans Event.isRefinedBy_trans hM.symbolsUnique hg b (.inl (Core.traceHooksDefaultOn hU)) h hf
    entries

/-- The guarded replacement theorem at every world. -/
theorem trace_replaceBody_isRefinedBy_of_from_world (hM : M.Valid)
    {g : Func CoreDialect} (hg : g ∈ M.funcs) (b : Region CoreDialect)
    (hU : ∀ g' ∈ M.funcs, copyFree g' = true)
    (h : g.traceRunsFrom lay ρ L M ⊑
      (g.replaceBody g.name b).traceRunsFrom lay ρ L (M.replaceBody g.name b))
    (hf : f ∈ M.funcs)
    (entries : letI := DialectTrace.stepAt (d := CoreDialect) lay ρ L
      ∀ a : HVector toType (f.params.map (·.2)), f.name ≠ g.name →
        let s := TraceState.init (RunItems.start CoreDialect lay ρ L)
        f.GuardedEntry (DialectTrace.Acts CoreDialect) (traceAgree lay ρ) M
          (M.replaceBody g.name b) a.toDVals s a.toDVals s
          (fun callee v t v' t' => callee.GuardedEntry (DialectTrace.Acts CoreDialect)
            (traceAgree lay ρ) M M v t v' t')) :
    ∀ a w t', (traceObservable ((f.replaceBody g.name b).observedRuns lay ρ L μ
        (M.replaceBody g.name b) a)).atWorld w t' →
      ∃ s, traceObservable (f.observedRuns lay ρ L μ M a) s ∧ s ⊑ t' :=
  FuncTraceRuns.isRefinedBy_iff_world.1
    (trace_replaceBody_isRefinedBy_of_from lay ρ L μ hM hg b hU h hf entries)

end Core

end Koan
