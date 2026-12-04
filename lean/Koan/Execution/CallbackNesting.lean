import Koan.Execution.CallbackScript

namespace Koan.CallbackTrace

variable {E A R T : Type}

/-- An internal callback return needs a suspended frame; a request leaves
one suspended. Ordinary events and final answers need no such frame. -/
def depthChange : α ⊕ β → Nat
  | .inl _ => 0
  | .inr _ => 1

theorem Cursor.add_depth (c : Cursor E A R T) (a : Observation E A R T) :
    (c.add a).frames.length = c.frames.length := by
  cases c with | mk roots frames => cases frames <;> rfl

/-- Step a cursor whose nesting matches the pending invocation, deriving
the precise depth of the cursor after this phase, even on an open prefix. -/
theorem Cursor.step_depth (c : Cursor E A R T) (p : Phase E A R T) (n : Nat)
    (before : c.frames.length = n + depthChange p.event) :
    ∃ c', c.step p = some c' ∧ c'.frames.length = n + depthChange p.answer := by
  rcases p with ⟨(e|t), (a|r)⟩
  · exact ⟨_, rfl, (c.add_depth _).trans before⟩
  · exact ⟨_, rfl, congrArg (· + 1) before⟩
  · rcases c with ⟨roots, (_|⟨f,stack⟩)⟩
    · simp [depthChange] at before
    · refine ⟨_, rfl, (Cursor.add_depth _ _).trans ?_⟩
      simpa [depthChange] using before
  · rcases c with ⟨roots, (_|⟨f,stack⟩)⟩
    · simp [depthChange] at before
    · exact ⟨_, rfl, before⟩

/-- A reverse-chronological execution prefix has a projection at a known
number of suspended callbacks. -/
def Recorded (n : Nat) (rev : List (Phase E A R T)) : Prop :=
  ∃ (c : Cursor E A R T), rev.reverse.foldlM Cursor.step {} = some c ∧ c.frames.length = n

theorem Recorded.empty : Recorded (E := E) (A := A) (R := R) (T := T) 0 [] := ⟨{},rfl,rfl⟩

theorem Recorded.next {rev : List (Phase E A R T)} {n : Nat} (p : Phase E A R T)
    (h : Recorded (n + depthChange p.event) rev) : Recorded (n + depthChange p.answer) (p :: rev) := by
  obtain ⟨c,walk,dep⟩ := h
  obtain ⟨next,hs,after⟩ := c.step_depth p n dep
  exact ⟨next, by simp [List.foldlM_append, walk, hs], after⟩

theorem Recorded.project {n : Nat} {rev : List (Phase E A R T)} (h : Recorded n rev) :
    ∃ observations, project rev.reverse = some observations ∧ observations.flatMap Observation.phases = rev.reverse := by
  obtain ⟨c,walk,_⟩ := h
  have p : CallbackTrace.project rev.reverse = some c.observe := by simp [CallbackTrace.project, walk]
  exact ⟨_, p, project_phases _ _ p⟩

end Koan.CallbackTrace

namespace Koan.CallbackWorld

open CallbackTrace

variable {d : Dialect} [TyDenote d.Ty] {E A N W : Type} {w : N → Nat}
  [DecidableEq N] [DecidableEq d.Ty] [TyRefinement d.Ty] [TyPointers d.Ty] [DialectValidation d]

def _root_.Koan.CallBoundary.depth : CallBoundary d → Nat
  | .invoke _ => 0
  | .returned _ => 1

/-- A forbidden callback and a successful callback request both record the
request. A forbidden request has no return or final answer. -/
def transferDepth : Except String (CallResponse d) → Nat
  | .ok (.finish _) => 0
  | .ok (.invoke ..) | .error _ => 1

theorem step_depth {surface : Surface d E A} {access : Permissions d} {names : Nat → N}
    {mod : Module d} {name : Name} {params results : List d.Ty} {boundary : CallBoundary d} {choice : Choice d}
    {s : TraceState N w} {r : StepResult d E A N w} (h : step surface access names mod name params results boundary choice s = .ok r) :
    depthChange r.act.event = boundary.depth ∧ depthChange r.act.answer = transferDepth r.transfer := by
  cases boundary <;> cases choice <;> simp only [step] at h
  all_goals repeat' first | split at h | cases h; exact ⟨rfl,rfl⟩ | cases h

theorem Reader.word_depth {reader : Reader d W} {surface : Surface d E A} {access : Permissions d} {names : Nat → N}
    {mod : Module d} {name : Name} {params results : List d.Ty} {boundary : CallBoundary d} {word : W} {s : TraceState N w}
    {next act after} (h : reader.word surface access names mod name params results boundary word s = .ok (next,act,after)) :
    depthChange act.event = boundary.depth ∧ depthChange act.answer = transferDepth next := by
  unfold Reader.word at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i r hr
  cases h
  exact step_depth hr

end Koan.CallbackWorld
