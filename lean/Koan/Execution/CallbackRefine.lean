import Koan.Execution.CallbackScript
import Koan.Execution.TraceFinite
import Koan.Execution.ReplaceBody

/-!
# World responses on refining call boundaries

At one answer position the world chooses a final payload or a callback request. A request fixes the callee, argument types, external values and memory actions. Preparing the same choice at related states applies its actions first. The resulting transfer agrees when the incoming values refine and the two escaped-handle lists agree after the arguments escape.
-/

namespace Koan.CallbackWorld

variable {d : Dialect} [TyDenote d.Ty] {E A N : Type} {w : N → Nat}
  [DecidableEq N] [DecidableEq d.Ty] [TyRefinement d.Ty] [TyPointers d.Ty] [DialectValidation d]

theorem step_answer {surface : Surface d E A} {access : Permissions d} {names : Nat → N}
    {mod : Module d} {name : Name} {params results : List d.Ty} {phase : CallBoundary d}
    {choice : Choice d} {s : TraceState N w} {r : StepResult d E A N w}
    (hs : step surface access names mod name params results phase choice s = .ok r) :
    r.act.answer = choice.answerOf surface := by
  cases choice <;> simp only [step] at hs
  all_goals repeat' first | split at hs | cases hs; rfl | cases hs

omit [DecidableEq N] [DecidableEq d.Ty] [TyRefinement d.Ty] [TyPointers d.Ty] [DialectValidation d] in
theorem Choice.answerOf_injective (surface : Surface d E A)
    (encode : ∀ a b, surface.answer a = surface.answer b → a = b) {x y : Choice d}
    (h : x.answerOf surface = y.answerOf surface) : x = y := by
  cases x <;> cases y <;> simp only [answerOf] at h
  · exact congrArg Choice.answer (encode _ _ (Sum.inl.inj h))
  · cases h
  · cases h
  · exact congrArg Choice.callback (Sum.inr.inj h)

/-- One world's answer fixes the response phase's complete successful
outcome. This includes the actual callback function and program arguments. -/
theorem respond_finite (surface : Surface d E A) (access : Permissions d) (names : Nat → N)
    (encode : ∀ a b, surface.answer a = surface.answer b → a = b)
    (mod : Module d) (name : Name) (params results : List d.Ty) (phase : CallBoundary d) :
    TraceFinitelyMany (respond (w := w) surface access names mod name params results phase) := by
  classical
  intro s stream
  by_cases existsResult : ∃ (next : CallResponse d) (trace : List (Phases d E A)) (after : TraceState N w),
      respond surface access names mod name params results phase s (.ok (next, trace, after)) ∧ Act.Agrees stream trace
  · obtain ⟨next, trace, after, ⟨choice, r, hr, h⟩, agrees⟩ := existsResult
    refine ⟨[(next, trace, after)], ?_⟩
    intro next' trace' after' path agrees'
    obtain ⟨choice', r', hr', h'⟩ := path
    have answerEq : choice.answerOf surface = choice'.answerOf surface := by
      rw [← step_answer hr, ← step_answer hr']
      cases how : r.transfer <;> simp only [how] at h
      · cases h
      cases how' : r'.transfer <;> simp only [how'] at h'
      · cases h'
      cases h; cases h'
      exact Option.some.inj ((agrees 0 _ rfl).symm.trans (agrees' 0 _ rfl))
    have same := Choice.answerOf_injective surface encode answerEq
    subst choice'
    rw [hr] at hr'; cases hr'
    exact List.mem_singleton.mpr (Except.ok.inj (h'.trans h.symm))
  · refine ⟨[], fun next tr after path agrees => False.elim ?_⟩
    exact existsResult ⟨next, tr, after, path, agrees⟩

omit [DialectValidation d] in
theorem prepare_refines {names : Nat → N} {s s' after' : TraceState N w} (hs : s ⊑ s')
    {types : List d.Ty} {payload : Payload d} {cb : Bool} {values : List (DVal d)}
    (hp : prepare names s' types payload cb = some (values, after')) :
    ∃ after, prepare names s types payload cb = some (values, after) ∧ after ⊑ after' := by
  unfold prepare at hp ⊢
  cases ha : WorldAct.applyAll names payload.actions s' with
  | none => simp [ha] at hp
  | some after'₀ =>
    obtain ⟨after, acts, refines⟩ := WorldAct.applyAll_isRefinedBy names payload.actions hs ha
    rw [ha] at hp
    rw [acts]
    have same : resolve names after types payload.values cb = resolve names after'₀ types payload.values cb := by
      unfold resolve
      rw [TraceState.fromWorldPtr_congr names refines.2]
    cases hv : resolve names after'₀ types payload.values cb with
    | none => simp [hv] at hp
    | some vs =>
      simp [hv] at hp
      rcases hp with ⟨eqv, eqs⟩
      subst values; subst after'
      exact ⟨after, by simp [same, hv], refines⟩

end Koan.CallbackWorld

namespace Koan.CallbackWorld

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [TyRefinement d.Ty] [TyPointers d.Ty]
  {E A N : Type} [DecidableEq N] {w : N → Nat} [HRefinement E E] [DialectValidation d]

inductive RelatedBoundary : CallBoundary d → CallBoundary d → Prop where
  | invoke {xs ys} (args : xs ⊑ ys) : RelatedBoundary (.invoke xs) (.invoke ys)
  | returned {xs ys} (values : xs ⊑ ys) : RelatedBoundary (.returned xs) (.returned ys)

instance returnedRefinement : HRefinement (Returned d) (Returned d) :=
  ⟨fun a b => a.values ⊑ b.values ∧ a.seen ⊑ b.seen⟩

instance phaseEventRefinement : HRefinement (E ⊕ Returned d) (E ⊕ Returned d) :=
  ⟨Sum.LiftRel HRefinement.IsRefinedBy HRefinement.IsRefinedBy⟩

/-- Two module tables in which the same world reaches corresponding functions. -/
structure Tables (access : Permissions d) (rename : Func d → Func d) (src tgt : Module d) : Prop where
  lookup : ∀ name, tgt.func? name = (src.func? name).map rename
  params : ∀ f, (rename f).params = f.params
  results : ∀ f, (rename f).results = f.results
  resultAttrs : ∀ f, (rename f).resultAttrs = f.resultAttrs
  exported : ∀ f, access.exported (rename f) = access.exported f
  allocations : ∀ name, tgt.runItems.func? name = src.runItems.func? name
  promises : ∀ name ts rs, noCallback access tgt name ts rs = noCallback access src name ts rs

def _root_.Koan.CallResponse.mapFunc (rename : Func d → Func d) : CallResponse d → CallResponse d
  | .finish vs => .finish vs
  | .invoke f vs => .invoke (rename f) vs

def Surface.Monotone (surface : Surface d E A) : Prop :=
  ∀ name args args' seen seen', args ⊑ args' → seen ⊑ seen' →
    surface.call name args seen ⊑ surface.call name args' seen'

omit [DialectValidation d] [DecidableEq d.Ty] in
theorem event_refines (surface : Surface d E A) (mono : surface.Monotone) (names : Nat → N)
    (name : Name) {s t : TraceState N w} (hs : s ⊑ t)
    {phase phase' : CallBoundary d} (phases : RelatedBoundary phase phase') :
    event surface names name s phase ⊑ event surface names name t phase' := by
  cases phases with
  | invoke args =>
    exact .inl (mono _ _ _ _ _ (TraceState.worldVal_isRefinedBy hs args) (TraceState.seen_isRefinedBy hs))
  | returned values =>
    exact .inr ⟨TraceState.worldVal_isRefinedBy hs values, TraceState.seen_isRefinedBy hs⟩

omit [TyDenote d.Ty] [TyRefinement d.Ty] [TyPointers d.Ty] in
theorem Tables.grant {access : Permissions d} {rename : Func d → Func d} {src tgt : Module d}
    (tables : Tables access rename src tgt) (names : Nat → N) {s t : TraceState N w} (escaped : s.escaped = t.escaped)
    (name : Name) (f : Func d) :
    granted access names src s name f = granted access names tgt t name (rename f) := by
  simp [granted, tables.exported, tables.allocations, escaped]

/-- For one actual target response at corresponding guarded phases, the
source admits exactly the same transfer. A callback goes to the related
function with identical program arguments. A promise violation faults on both. -/
theorem step_refines (surface : Surface d E A) (mono : surface.Monotone) (access : Permissions d)
    (names : Nat → N) {src tgt : Module d} {rename : Func d → Func d} (tables : Tables access rename src tgt)
    (name : Name) (params results : List d.Ty) {s t : TraceState N w} (before : s ⊑ t)
    {phase phase' : CallBoundary d} (phases : RelatedBoundary phase phase')
    (escaped : (s.escapeCall names (HasPtrs.ptrs phase.values)).escaped =
      (t.escapeCall names (HasPtrs.ptrs phase'.values)).escaped)
    (choice : Choice d) (r' : StepResult d E A N w)
    (target : step surface access names tgt name params results phase' choice t = .ok r') :
    ∃ r, step surface access names src name params results phase choice s = .ok r ∧
      r.transfer.map (CallResponse.mapFunc rename) = r'.transfer ∧ r.act ⊑ r'.act ∧ r.state ⊑ r'.state := by
  let s₁ := s.escapeCall names (HasPtrs.ptrs phase.values)
  let t₁ := t.escapeCall names (HasPtrs.ptrs phase'.values)
  have st : s₁ ⊑ t₁ := ⟨by simpa [s₁, t₁, TraceState.escapeCall_mem] using before.1, escaped⟩
  have views := event_refines surface mono names name st phases
  cases choice with
  | answer reply =>
    simp only [step] at target
    cases ht : prepare names (t.escapeCall names (HasPtrs.ptrs phase'.values)) results reply false with
    | none => rw [ht] at target; cases target
    | some p =>
      obtain ⟨vs,after'⟩ := p
      obtain ⟨after, ha, hr⟩ := prepare_refines st ht
      rw [ht] at target; cases target
      dsimp [s₁] at ha
      exact ⟨⟨.ok (.finish vs), ⟨event surface names name s₁ phase, .inl (surface.answer reply)⟩, after⟩,
        by simp [step, ha, s₁]; rfl, rfl, ⟨views, rfl⟩, hr⟩
  | callback req =>
    cases hg : src.func? req.name with
    | none =>
      have hg' := (tables.lookup req.name).trans (congrArg (Option.map rename) hg)
      simp [step, hg'] at target
    | some f =>
      have hg' : tgt.func? req.name = some (rename f) := by rw [tables.lookup, hg]; rfl
      simp only [step, hg', tables.params] at target
      cases ht : prepare names (t.escapeCall names (HasPtrs.ptrs phase'.values)) (f.params.map (·.2)) req.toPayload true with
      | none => rw [ht] at target; cases target
      | some p =>
        obtain ⟨vs,after'⟩ := p
        obtain ⟨after, ha, hr⟩ := prepare_refines st ht
        dsimp [s₁] at ha
        rw [ht] at target
        have grant := tables.grant names hr.2 req.name f
        by_cases allowed : granted access names tgt after' req.name (rename f) = true
        · have allowSrc := grant.trans allowed
          by_cases marked : noCallback access src name params results = true
          · simp [allowed, tables.promises, marked] at target; cases target
            exact ⟨⟨.error s!"external declaration @{name} promised nocallback", ⟨event surface names name s₁ phase, .inr req⟩, after⟩,
              by simp [step, hg, ha, allowSrc, marked, s₁]; rfl, rfl, ⟨views, rfl⟩, hr⟩
          · simp [allowed, tables.promises, marked] at target; cases target
            exact ⟨⟨.ok (.invoke f vs), ⟨event surface names name s₁ phase, .inr req⟩, after⟩,
              by simp [step, hg, ha, allowSrc, marked, s₁]; rfl, rfl, ⟨views, rfl⟩, hr⟩
        · simp [allowed] at target

end Koan.CallbackWorld
