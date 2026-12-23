import KoanTest.TraceDiverge

/-!
Tests of the engine of congruence in the callee over the traced runs of a
dialect with events, without divergence (ADR-2026-11-09-1540, stage 3c-1 of
pmatos/funk#233), on the toy emit dialect of `KoanTest.TraceDialect`, whose op `emit`
shows the event `0` to the world:

* refined arguments from a given traced state: `outMain` of
  `KoanTest.TraceDiverge`, run on poison from a traced state, is refined by
  `outMain` run on `5` from it, the traced state each return ends in
  included, divergence included;
* replacing `emitMain`'s body by itself, which refines it, gives a module
  that runs each call as `emitModule` does, in the traced layer;
* so each return and each UB of `emitMain`'s traced runs in that module is
  allowed by its traced runs in `emitModule`.
-/

namespace KoanTest.TraceCallee

open Koan Koan.Memory KoanTest.TraceDialect KoanTest.TraceArgs KoanTest.TraceDiverge

/-- Refinement of the emit dialect's typed values is reflexive. -/
theorem dval_refl (x : DVal EmitDialect) : x ⊑ x := ⟨rfl, Core.Ty.isRefinedBy_refl _⟩

/-- Refined operands from a traced state: `outMain` run on poison is refined
by `outMain` run on the value `5`, from the traced state it starts in, the
traced state each return ends in included, at every outcome, divergence
included. The guard keeps the escaped lists equal while the argument
values differ. The module has no declarations, so this works with any
external-call agreement, including one that never holds. -/
example (agree : CallInputRel OutDialect (TraceState Unit (unitsOf lay))) (s : TraceState Unit (unitsOf lay)) :
    traceObservable (outMain.traceRunsFrom lay Empty.elim RunItems.empty outModule
      (.cons .poison .nil, s)) ⊑
    traceObservable (outMain.traceRunsFrom lay Empty.elim RunItems.empty outModule
      (.cons (.value 5) .nil, s)) := by
  letI := DialectTrace.stepAt (d := OutDialect) lay Empty.elim RunItems.empty
  refine Func.traceRunsFrom_isRefinedBy_of_args lay Empty.elim RunItems.empty
    TraceHooksLaws.of_default out_traceFinite
    (fun g _ => out_traceOpsMonotone g agree) (out_traceOpsMonotone _ agree)
    ⟨trivial, trivial⟩ (TraceState.isRefinedBy_refl s) ?_
  refine ⟨fun c c' => c.s.escaped = c'.s.escaped, ?_, fun _ _ _ _ _ _ _ _ _ _ _ _ hs => hs.2⟩
  constructor
  · intros; trivial
  · exact fun _ _ ⟨c, t, F, hn, hm, ht⟩ => ⟨c, t, F, hn, hm, ht, hm.s.2⟩
  · exact fun _ _ _ _ _ _ _ _ _ _ _ ⟨a, t, s₁, hc, hr, ht, hs⟩ =>
      ⟨a, t, s₁, hc, hr, ht, hs, fun _ _ _ _ _ _ _ _ _ _ hs₂ => hs₂.2, fun _ => trivial⟩
  · exact fun _ _ _ _ _ _ _ _ _ _ _ ⟨a, t, s₁, hc, hr, ht, hs⟩ =>
      ⟨a, t, s₁, hc, hr, ht, hs, fun _ _ _ _ _ _ _ _ _ _ hs₂ => hs₂.2, fun _ => trivial⟩
  · exact fun _ _ _ _ _ _ _ _ _ declared _ => nomatch (show false = true from declared)

/-- `emitMain` with its own body, in `emitModule` with that body, refines
`emitMain` in `emitModule`, from every traced state: replacing a body by
itself changes neither, as the kernel computes. -/
theorem self_isRefinedBy :
    emitMain.traceRunsFrom lay Empty.elim RunItems.empty emitModule ⊑
      (emitMain.replaceBody emitMain.name emitMain.body).traceRunsFrom lay Empty.elim
        RunItems.empty (emitModule.replaceBody emitMain.name emitMain.body) := by
  exact FuncTraceRuns.isRefinedBy_refl (Act.isRefinedBy_refl fun _ => rfl)
    (fun o : List (DVal EmitDialect) × TraceState Unit (unitsOf lay) =>
      (⟨List.isRefinedBy_refl dval_refl o.1, TraceState.isRefinedBy_refl o.2⟩ : o ⊑ o)) _

/-- Replacing `emitMain`'s body by one that refines it gives a module that
runs each call as `emitModule` does, in the traced layer. -/
theorem callsRefined :
    letI := DialectTrace.stepAt (d := EmitDialect) lay Empty.elim RunItems.empty
    TraceCallsRefined (DialectTrace.Acts EmitDialect) Unit (unitsOf lay) emitModule
      (emitModule.replaceBody emitMain.name emitMain.body) :=
  Module.replaceBody_traceCallsRefined lay Empty.elim RunItems.empty TraceHooksLaws.of_default emit_traceFinite
    (fun g _ => traceOpsMonotone g) Core.Ty.isRefinedBy_trans (fun h₁ h₂ => h₁.trans h₂)
    (by decide) (List.mem_singleton_self _) _ self_isRefinedBy

/-- So each return of `emitMain`'s traced runs in the module with its body
replaced is allowed by its traced runs in `emitModule`. -/
example (tr : List (DialectTrace.Acts EmitDialect))
    (o : ObservedEnd (unitsOf lay) (fun _ => ()) (List (DVal EmitDialect)))
    (h : traceObservable (emitMain.observedRuns lay Empty.elim RunItems.empty (fun _ => ())
      (emitModule.replaceBody emitMain.name emitMain.body) .nil) (.ret tr o)) :
    ∃ t, traceObservable (runs .nil) t ∧
      t ⊑ (.ret tr o : TOutcome (DialectTrace.Acts EmitDialect) _) :=
  Func.traceRuns_calls_ret_allowed lay Empty.elim RunItems.empty (fun _ => ()) AddrRule.ignore
    TraceHooksLaws.of_default (.inl (TraceHooksDefault.on _)) Core.Ty.isRefinedBy_trans (fun g _ => traceOpsMonotone g) callsRefined
    (traceOpsMonotone emitMain) (by exact trivial) h

/-- And each UB of `emitMain`'s traced runs in that module is allowed by UB
of its traced runs in `emitModule`. -/
example (tr : List (DialectTrace.Acts EmitDialect)) (r : String)
    (h : traceObservable (emitMain.observedRuns lay Empty.elim RunItems.empty (fun _ => ())
      (emitModule.replaceBody emitMain.name emitMain.body) .nil) (.ub tr r)) :
    ∃ t, traceObservable (runs .nil) t ∧
      t ⊑ (.ub tr r : TOutcome (DialectTrace.Acts EmitDialect)
        (ObservedEnd (unitsOf lay) (fun _ => ()) (List (DVal EmitDialect)))) :=
  Func.traceRuns_calls_ub_allowed lay Empty.elim RunItems.empty (fun _ => ()) AddrRule.ignore
    TraceHooksLaws.of_default (.inl (TraceHooksDefault.on _)) (fun g _ => traceOpsMonotone g) callsRefined (traceOpsMonotone emitMain) (by exact trivial) h

end KoanTest.TraceCallee
