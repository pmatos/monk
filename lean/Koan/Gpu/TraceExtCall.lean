import Koan.Gpu.Runs
import Koan.Core.Trace
import Koan.Sum.Pointers
import Koan.Sum.Trace

/-!
# External calls in the sum of the core and GPU

CoreGpu inherits the core's external calls through the dialect sum. The GPU
adds operations but no value types, so every declaration takes and returns
core values. A sum outcome injects the result values and the one core act.
Refinement and finite branching at fixed answers follow from this description.
-/

namespace Koan.Gpu

variable [WorkItem]

/-- The traced semantics of `gpu` over the core: it shows no event, and each
op runs by its rule with memory, on the memories of the traced state. -/
instance gpu_instDialectTrace : DialectTrace GpuDialect := DialectTrace.ofMem GpuDialect

/-- The traced semantics of `gpu` lifts its semantics with memory. -/
instance gpu_liftsMem : LiftsMem GpuDialect := DialectTrace.ofMem_liftsMem GpuDialect

/-- A call of `gpu` does the default at the places of a signature in the
traced layer. -/
instance gpu_traceHooksDefault : TraceHooksDefault GpuDialect :=
  TraceHooksDefault.of_liftsMem memHooksDefault

/-- The traced semantics of the sum: the sum of the core's and `gpu`'s, which
shows the core's events. -/
instance coreGpu_instDialectTrace : DialectTrace CoreGpu := Dialect.sum.instDialectTrace

/-- GPU introduces no type of its own. -/
def coreTy : CoreGpu.Ty → Core.Ty
  | .inl t => t
  | .inr e => e.elim

/-- A value of any CoreGpu type, at its underlying core type. -/
def coreVal : DVal CoreGpu → DVal CoreDialect
  | ⟨.inl t, v⟩ => ⟨t, v⟩
  | ⟨.inr e, _⟩ => e.elim

omit [WorkItem] in
theorem ExternalCall.coreTypes (ts : List (Core.Ty ⊕ Empty)) :
    ts.mapM Sum.getLeft? = some (ts.map coreTy) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases t with
    | inl t =>
      rw [List.mapM_cons]
      change (do let xs ← ts.mapM Sum.getLeft?; pure (t :: xs)) = _
      rw [ih]
      rfl
    | inr e => exact e.elim

omit [WorkItem] in
theorem ExternalCall.coreValues (vs : List (DVal CoreGpu)) :
    vs.mapM Dialect.sum.DVal.ofSum? = some (vs.map coreVal) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨t, v⟩ := v
    cases t with
    | inl t => simp [List.mapM_cons, ih, Dialect.sum.DVal.ofSum?, coreVal]
    | inr e => exact e.elim

variable {N : Type} [DecidableEq N] (lay : N → MemLayout)
  (ρ : DialectEffects.Mem CoreGpu → N) (L : RunItems)

/-- Each declaration call of the sum has exactly the core's outcomes, with
the values and the single visible act injected into the sum. -/
theorem extCall_iff (g : Name) (args : List (DVal CoreGpu)) (rs : List CoreGpu.Ty)
    (s : TraceState N (unitsOf lay)) (e : TraceEnd (DialectTrace.Acts CoreGpu) _ _) :
    letI := DialectTrace.traceAt (d := CoreGpu) lay ρ L
    DialectExtCall.extCall (d := CoreGpu) (m := TraceM (DialectTrace.Acts CoreGpu) _) g args rs s e ↔
      ∃ vs a s',
        Core.traceExtCall (fun n => ρ (.inl n)) g (args.map coreVal) (rs.map coreTy) s
          (.ok (vs, [a], s')) ∧ e = .ok (vs.map (Dialect.sum.DVal.toSum (e := GpuExt)), [Act.inl a], s') := by
  letI := DialectTrace.traceAt (d := CoreGpu) lay ρ L
  dsimp only [DialectExtCall.extCall, DialectTrace.traceAt, coreGpu_instDialectTrace,
    Dialect.sum.instDialectTrace, Core.instDialectTrace]
  erw [ExternalCall.coreValues, ExternalCall.coreTypes rs]
  simp only [← bind_pure_comp]
  constructor
  · rintro ⟨_, hm, rfl⟩
    rcases (TraceM.bind_apply _ _ _ _).1 hm with ⟨vs, tr, s', _, hc, hp, rfl⟩ | ⟨_, _, hc, _⟩
    · obtain ⟨_, _, _, _, _, _, he⟩ := (Core.traceExtCall_iff _).1 hc
      cases he
      cases (hp : _ = _)
      exact ⟨_, _, _, hc, rfl⟩
    · obtain ⟨_, _, _, _, _, _, he⟩ := (Core.traceExtCall_iff _).1 hc
      cases he
  · rintro ⟨vs, a, s', hc, rfl⟩
    exact ⟨_, (TraceM.bind_apply _ _ _ _).2 (.inl ⟨_, _, _, _, hc, rfl, rfl⟩), rfl⟩

/-- Every world reply admitted by the sum has the result types of the call. -/
theorem extCall_types (g : Name) (args : List (DVal CoreGpu)) (rs : List CoreGpu.Ty)
    (s s' : TraceState N (unitsOf lay)) (vs : List (DVal CoreGpu)) (tr : List (DialectTrace.Acts CoreGpu)) :
    letI := DialectTrace.traceAt (d := CoreGpu) lay ρ L
    DialectExtCall.extCall (d := CoreGpu) (m := TraceM (DialectTrace.Acts CoreGpu) _) g args rs s
      (.ok (vs, tr, s')) → vs.map (·.1) = rs := by
  intro h
  obtain ⟨vs₀, a, u, hc, he⟩ := (extCall_iff lay ρ L _ _ _ _ _).1 h
  cases he
  have ht := Core.traceExtCall_types _ hc
  have hr := Dialect.sum.eq_map_of_mapM_getLeft (ExternalCall.coreTypes rs)
  exact (show (vs₀.map (Dialect.sum.DVal.toSum (e := GpuExt))).map (·.1) =
      (vs₀.map (·.1)).map (Sum.inl (β := Empty)) by simp only [List.map_map]; rfl).trans
    ((congrArg (List.map (Sum.inl (β := Empty))) ht).trans hr.symm)

/-- At every state the sum admits a typed result for a declaration. The core
world can choose poison at each result type with no memory actions. -/
theorem extCall_exists (g : Name) (args : List (DVal CoreGpu)) (rs : List CoreGpu.Ty)
    (s : TraceState N (unitsOf lay)) :
    letI := DialectTrace.traceAt (d := CoreGpu) lay ρ L
    ∃ vs tr s', DialectExtCall.extCall (d := CoreGpu) (m := TraceM (DialectTrace.Acts CoreGpu) _)
      g args rs s (.ok (vs, tr, s')) ∧ vs.map (·.1) = rs := by
  letI := DialectTrace.traceAt (d := CoreGpu) lay ρ L
  obtain ⟨vs, tr, s', hc⟩ := Core.traceExtCall_exists (fun n => ρ (.inl n)) g
    (args.map coreVal) (rs.map coreTy) s
  obtain ⟨_, _, _, _, _, _, he⟩ := (Core.traceExtCall_iff _).1 hc
  cases he
  have h := (extCall_iff lay ρ L g args rs s _).2 ⟨_, _, _, hc, rfl⟩
  exact ⟨_, _, _, h, extCall_types lay ρ L _ _ _ _ _ _ _ h⟩

/-- The sum inherits the external-call progress obligation at every work-item. -/
theorem extCall_progress :
    letI := DialectTrace.traceAt (d := CoreGpu) lay ρ L
    ExtTraceProgress CoreGpu (DialectTrace.Acts CoreGpu) (TraceState N (unitsOf lay)) := by
  letI := DialectTrace.traceAt (d := CoreGpu) lay ρ L
  constructor
  · intro g args rs s
    obtain ⟨vs, tr, s', h, _⟩ := extCall_exists lay ρ L g args rs s
    exact ⟨_, h⟩
  · intro g args rs s vs tr s'
    exact extCall_types lay ρ L g args rs s s' vs tr

omit [WorkItem] in
theorem ExternalCall.coreVal_refines {x y : DVal CoreGpu} (h : x ⊑ y) : coreVal x ⊑ coreVal y := by
  obtain ⟨t, x⟩ := x
  obtain ⟨t', y⟩ := y
  obtain ⟨eq, h⟩ := h
  change t = t' at eq
  subst t'
  cases t with
  | inl t => exact ⟨rfl, h⟩
  | inr e => exact e.elim

omit [WorkItem] in
theorem ExternalCall.toSum_refines {x y : DVal CoreDialect} (h : x ⊑ y) :
    Dialect.sum.DVal.toSum (e := GpuExt) x ⊑ Dialect.sum.DVal.toSum (e := GpuExt) y := by
  obtain ⟨t, x⟩ := x
  obtain ⟨t', y⟩ := y
  obtain ⟨eq, h⟩ := h
  change t = t' at eq
  subst t'
  exact ⟨rfl, h⟩

omit [WorkItem] in
theorem ExternalCall.map_refines {α β : Type} [HRefinement α α] [HRefinement β β] (f : α → β)
    (hf : ∀ {x y}, x ⊑ y → f x ⊑ f y) :
    ∀ {xs ys : List α}, xs ⊑ ys → xs.map f ⊑ ys.map f
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨hf h.1, ExternalCall.map_refines f hf h.2⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

omit [WorkItem] in
theorem ExternalCall.corePtrs (xs : List (DVal CoreGpu)) :
    HasPtrs.ptrs (xs.map coreVal) = HasPtrs.ptrs xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨t, x⟩ := x
    cases t with
    | inr e => exact e.elim
    | inl t =>
      exact congrArg (fun ps => TyPointers.ptrs (Ty := Core.Ty) (t := t) x ++ ps) ih

/-- A declaration in the sum refines under ordered escape agreement because
its values carry the same pointers and the sum preserves the core's act. -/
theorem extCall_monotone (g : Name) (ts rs : List CoreGpu.Ty) :
    letI := DialectTrace.traceAt (d := CoreGpu) lay ρ L
    ExtTraceMonotone (d := CoreGpu) (B := DialectTrace.Acts CoreGpu) (σ := TraceState N (unitsOf lay))
      g ts rs (ExtAgree.escaped (d := CoreGpu) (fun n => ρ (.inl n))) := by
  letI := DialectTrace.traceAt (d := CoreGpu) lay ρ L
  intro args args' ha s s' hs hesc e' ht
  obtain ⟨vs', a', u', h', rfl⟩ := (extCall_iff lay ρ L _ _ _ _ _).1 ht
  have he : ExtAgree.escaped (d := CoreDialect) (fun n => ρ (.inl n))
      (args.toDVals.map coreVal) s (args'.toDVals.map coreVal) s' := by
    simpa only [ExtAgree.escaped, ExternalCall.corePtrs] using hesc
  obtain ⟨e, hc, hr⟩ := Core.traceExtCall_isRefinedBy _
    (ExternalCall.map_refines coreVal ExternalCall.coreVal_refines (HVector.toDVals_isRefinedBy ha)) hs he g _ _ h'
  obtain ⟨_, _, _, _, _, _, rfl⟩ := (Core.traceExtCall_iff _).1 hc
  refine ⟨_, (extCall_iff lay ρ L _ _ _ _ _).2 ⟨_, _, _, hc, rfl⟩,
    ExternalCall.map_refines _ ExternalCall.toSum_refines hr.1, ⟨⟨.inl hr.2.1.1.1, congrArg Sum.inl hr.2.1.1.2⟩, trivial⟩, hr.2.2⟩

/-- Project the world's answers to the core side and inject the corresponding
finite list of outcomes. Every actual call has just one core act. -/
theorem extCall_finite (g : Name) (args : List (DVal CoreGpu)) (rs : List CoreGpu.Ty) :
    letI := DialectTrace.traceAt (d := CoreGpu) lay ρ L
    TraceFinitelyMany (DialectExtCall.extCall (d := CoreGpu)
      (m := TraceM (DialectTrace.Acts CoreGpu) (TraceState N (unitsOf lay))) g args rs) := by
  letI := DialectTrace.traceAt (d := CoreGpu) lay ρ L
  intro s ans
  obtain ⟨outs, ho⟩ := Core.traceExtCall_finite (fun n => ρ (.inl n)) g (args.map coreVal)
    (rs.map coreTy) s (fun i => (ans i).bind Sum.getLeft?)
  refine ⟨outs.map fun (vs, tr, u) => (vs.map (Dialect.sum.DVal.toSum (e := GpuExt)), tr.map Act.inl, u), ?_⟩
  intro vs tr u h ha
  obtain ⟨vs₀, a, u₀, hc, he⟩ := (extCall_iff lay ρ L _ _ _ _ _).1 h
  cases he
  apply List.mem_map.mpr
  refine ⟨_, ho _ _ _ hc ?_, rfl⟩
  intro i b hb
  cases i with
  | zero =>
    cases hb
    dsimp only
    erw [ha 0 a.inl rfl]
    rfl
  | succ i => simp at hb

end Koan.Gpu
