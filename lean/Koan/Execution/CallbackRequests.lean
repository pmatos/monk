import Koan.Execution.CallbackExchanges
import Koan.Execution.CallbackRuns
import Koan.Execution.CallbackRefine
import Koan.Execution.TraceObligationLaws

/-!
# Requests admitted at a guarded boundary

A pair of reached call boundaries fixes one world choice on both sides. A legal callback goes to corresponding functions in their own module tables. The already escaped handles and the handles exposed at this boundary determine the values the world can pass.
-/

namespace Koan.CallbackWorld

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [TyRefinement d.Ty] [TyPointers d.Ty]
  {E A N : Type} [DecidableEq N] {w : N → Nat} [DialectValidation d]

theorem selected {surface : Surface d E A} {access : Permissions d} {names : Nat → N}
    {mod : Module d} {name : Name} {params results : List d.Ty} {boundary : CallBoundary d} {choice : Choice d}
    {s : TraceState N w} {r : StepResult d E A N w} {f : Func d} {args : List (DVal d)}
    (h : step surface access names mod name params results boundary choice s = .ok r)
    (transfer : r.transfer = .ok (.invoke f args)) : ∃ called, mod.func? called = some f := by
  cases choice <;> simp only [step] at h
  all_goals repeat' first | split at h | cases h | cases transfer | exact ⟨_,by assumption⟩

def marks {X : Type} (tick : Bool) (x : X) : List (Step X) :=
  if tick then [.tick,.act x] else [.act x]

theorem acts_marks {X : Type} (tick : Bool) (x : X) : Step.actsOf (marks tick x) = [x] := by
  cases tick <;> rfl

theorem mark_path {X σ V : Type} (tick : Bool) (prog : TraceM X σ V) (s : σ) (out : TraceEnd (Step X) σ V) :
    mark tick prog s out ↔ ∃ e, prog s e ∧ out = (e.mapActs (fun x => [Step.act x])).after (if tick then [.tick] else []) := by
  cases tick with
  | false =>
    simp only [mark,Bool.false_eq_true,ite_false,TraceEnd.after_nil]
    rfl
  | true =>
    simp only [mark,ite_true]
    rw [TraceM.bind_apply]
    constructor
    · rintro (⟨_,t,s',e,ht,⟨q,hq,rfl⟩,rfl⟩ | ⟨_,_,ht,_⟩)
      · cases ht
        exact ⟨q,hq,rfl⟩
      · cases ht
    · rintro ⟨e,h,rfl⟩
      exact .inl ⟨(),[.tick],s,_,rfl,⟨e,h,rfl⟩,rfl⟩

def resultTrace (tick : Bool) (r : StepResult d E A N w) : TraceEnd (Step (Phases d E A)) (TraceState N w) (CallResponse d) :=
  match r.transfer with
  | .error why => .error (why,marks tick r.act)
  | .ok how => .ok (how,marks tick r.act,r.state)

theorem marked_iff (tick : Bool) (surface : Surface d E A) (access : Permissions d) (names : Nat → N)
    (mod : Module d) (name : Name) (params results : List d.Ty) (phase : CallBoundary d) (s : TraceState N w) (out) :
    mark tick (respond surface access names mod name params results phase) s out ↔
      ∃ choice r, step surface access names mod name params results phase choice s = .ok r ∧ out = resultTrace tick r := by
  rw [mark_path]
  constructor
  · rintro ⟨_,⟨c,r,h,rfl⟩,rfl⟩
    exact ⟨c,r,h,by cases tick <;> cases ht : r.transfer <;> simp [ht,resultTrace,marks,TraceEnd.mapActs,TraceEnd.after]⟩
  · rintro ⟨c,r,h,rfl⟩
    refine ⟨_,⟨c,r,h,rfl⟩,?_⟩
    cases tick <;> cases ht : r.transfer <;> simp [ht,resultTrace,marks,TraceEnd.mapActs,TraceEnd.after]

end Koan.CallbackWorld

namespace Koan.CallbackWorld

open Memory CallInteraction

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d]
  [DialectCall d] [DialectEffects d] [DialectTrace d] [DialectValidation d]
  [TyRefinement d.Ty] [TyPointers d.Ty] {N : Type} [DecidableEq N]
  (lay : N → MemLayout) (names : Nat → N) (ρ : DialectEffects.Mem d → N) (items : RunItems)
  (surface : Surface d (DialectTrace.Event d) (DialectTrace.Answer d)) (access : Permissions d)

def enterBody (mod : Module d) : Body d (Acts d) N (unitsOf lay) :=
  letI := markedOps (d := d) lay ρ items
  fun k g vs => do
    let (body,env) ← liftExcept (g.enter vs)
    inFrame (Func.runOps (protocol := .ofResponses (markedResponse (d := d) lay names surface access)) mod k g env body)

theorem enterBody_up (mod : Module d) (j n : Nat) (g : Func d) (vs : List (DVal d)) :
    Up j (enterBody lay names ρ items surface access mod n g vs) (enterBody lay names ρ items surface access mod (n+j) g vs) := by
  letI := markedOps (d := d) lay ρ items
  apply Up.bind
  rintro ⟨body,env⟩
  apply Up.frame
  exact runOps_up j _ mod n g env body

def boundaryGuard : Gate d N (unitsOf lay) :=
  fun p s p' t => RelatedBoundary p p' ∧ s ⊑ t ∧
    (s.escapeCall names (HasPtrs.ptrs p.values)).escaped = (t.escapeCall names (HasPtrs.ptrs p'.values)).escaped

end Koan.CallbackWorld

namespace Koan.CallbackWorld

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [TyRefinement d.Ty] [TyPointers d.Ty]
  {E A N : Type} [DecidableEq N] {w : N → Nat} [HRefinement E E] [DialectValidation d]


/-- Two concrete dispatches of the same request at an already guarded
boundary. Keeping these actual witnesses makes a private, unescaped function
ineligible and lets equal-state entries use determinism directly. -/
def Invited (gate : CallInteraction.Gate d N w) (surface : Surface d E A) (access : Permissions d)
    (names : Nat → N) (src tgt : Module d) (rename : Func d → Func d) (name : Name) (ps rs : List d.Ty) :
    CallInteraction.Reach d N w := fun f vals after after' =>
  ∃ p before p' before' choice r r', gate p before p' before' ∧
    step surface access names src name ps rs p choice before = .ok r ∧
    step surface access names tgt name ps rs p' choice before' = .ok r' ∧
    r.transfer = .ok (.invoke f vals) ∧ r'.transfer = .ok (.invoke (rename f) vals) ∧
    r.state = after ∧ r'.state = after' ∧ after ⊑ after'

omit [HRefinement E E] in
theorem Invited.named {gate : CallInteraction.Gate d N w} {surface : Surface d E A} {access : Permissions d}
    {names : Nat → N} {src tgt : Module d} {rename : Func d → Func d} {name : Name} {ps rs : List d.Ty}
    {g vals after after'} (h : Invited gate surface access names src tgt rename name ps rs g vals after after') :
    ∃ sym, src.func? sym = some g := by
  obtain ⟨_,_,_,_,_,_,_,_,hs,_,hv,_⟩ := h
  exact selected hs hv

omit [HRefinement E E] in
/-- The same response word at identical entries reaches the very same
callback state. No property of a private function that the world could
not invoke is needed for this self-comparison. -/
theorem Invited.equal {surface : Surface d E A} {access : Permissions d} {names : Nat → N}
    {M : Module d} {name : Name} {ps rs : List d.Ty} {g vals} {after after' : TraceState N w}
    (h : Invited (fun p s q t => p = q ∧ s = t) surface access names M M id name ps rs g vals after after') :
    after = after' := by
  obtain ⟨_,_,_,_,_,a,b,⟨rfl,rfl⟩,hs,ht,_,_,rfl,rfl,_⟩ := h
  rw [hs] at ht
  cases ht
  rfl

/-- At every guarded phase the same world choice either returns identical
translated values, enters corresponding module functions on identical
arguments, or reports the same promise violation. Both callback arguments
and returned states refer to their current escaped handles. -/
theorem matches_invited (gate : CallInteraction.Gate d N w) (tick : Bool) (surface : Surface d E A) (mono : surface.Monotone) (access : Permissions d)
    (names : Nat → N) {src tgt : Module d} {rename : Func d → Func d} (tables : Tables access rename src tgt)
    (name : Name) (params results : List d.Ty) {s t : TraceState N w} (before : s ⊑ t)
    {phase phase' : CallBoundary d} (phases : RelatedBoundary phase phase')
    (admitted : gate phase s phase' t)
    (escaped : (s.escapeCall names (HasPtrs.ptrs phase.values)).escaped =
      (t.escapeCall names (HasPtrs.ptrs phase'.values)).escaped) :
    CallInteraction.Matches rename (Invited gate surface access names src tgt rename name params results)
      (mark tick (respond surface access names src name params results phase) s)
      (mark tick (respond surface access names tgt name params results phase') t) := by
  have pair := step_refines surface mono access names tables name params results before phases escaped
  constructor
  · intro why u' path
    obtain ⟨c,r',h',he⟩ := (marked_iff ..).1 path
    obtain ⟨r,h,eq,act,_⟩ := pair c r' h'
    cases hsrc : r.transfer <;> simp only [hsrc,Except.map] at eq
    · rw [resultTrace,← eq] at he
      cases he
      refine ⟨marks tick r.act,(marked_iff ..).2 ⟨c,r,h,by simp [resultTrace,hsrc]⟩,?_⟩
      simp only [acts_marks]
      exact ⟨act,trivial⟩
    · rw [resultTrace,← eq] at he
      cases he
  · intro vs u' after' path
    obtain ⟨c,r',h',he⟩ := (marked_iff ..).1 path
    obtain ⟨r,h,eq,act,state⟩ := pair c r' h'
    cases hsrc : r.transfer with
    | error why =>
      simp only [hsrc,Except.map] at eq
      rw [resultTrace,← eq] at he
      cases he
    | ok how =>
      cases how with
      | finish ys =>
        simp only [hsrc,Except.map,CallResponse.mapFunc] at eq
        rw [resultTrace,← eq] at he
        cases he
        refine ⟨marks tick r.act,r.state,(marked_iff ..).2 ⟨c,r,h,by simp [resultTrace,hsrc]⟩,?_,state⟩
        simp only [acts_marks]
        exact ⟨act,trivial⟩
      | invoke f xs =>
        simp only [hsrc,Except.map,CallResponse.mapFunc] at eq
        rw [resultTrace,← eq] at he
        cases he
  · intro g' vs u' after' path
    obtain ⟨c,r',h',he⟩ := (marked_iff ..).1 path
    obtain ⟨r,h,eq,act,state⟩ := pair c r' h'
    cases hsrc : r.transfer with
    | error why =>
      simp only [hsrc,Except.map] at eq
      rw [resultTrace,← eq] at he
      cases he
    | ok how =>
      cases how with
      | finish ys =>
        simp only [hsrc,Except.map,CallResponse.mapFunc] at eq
        rw [resultTrace,← eq] at he
        cases he
      | invoke f xs =>
        simp only [hsrc,Except.map,CallResponse.mapFunc] at eq
        rw [resultTrace,← eq] at he
        cases he
        refine ⟨f,marks tick r.act,r.state,rfl,(marked_iff ..).2 ⟨c,r,h,by simp [resultTrace,hsrc]⟩,?_,phase,s,phase',t,c,r,r',admitted,h,h',hsrc,eq.symm,rfl,rfl,state⟩
        simp only [acts_marks]
        exact ⟨act,trivial⟩

end Koan.CallbackWorld
