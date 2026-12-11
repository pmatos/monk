import Koan.Execution.MemoryCallSteps
import Koan.Execution.MemoryBindLaws

/-!
# What a call does at a signature's places, with memory

A call makes its result slots, gives its callee its arguments, and gives
its results (`Func.callBody`), each by the dialect's hooks (#53). With
memory, each hook is a computation of the state layer. This section lifts
what holds of each hook to the lists a call runs them on, and to the call:

* the arguments a callee receives, and the results a call gives, keep
  their types, whatever the hooks do;
* no path of a call is stuck when no path of its callee's body is, on any
  arguments of the call's types and from any memories;
* a call has a path when its hooks have an outcome from any memories
  (`HooksHaveOutcome`) and its callee's body has a path;
* a call returns values of the types its callee's body does;
* when its hooks are monotone (`HooksStateMonotone`), from memories that
  refine others, the slots a call makes are slots it may make from the
  others, and the arguments and results it gives, on values that refine
  others, refine those it gives on the others.
-/

namespace Koan

open SetM Memory

variable {σ : Type} {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d]
  [DialectDenote d (StateT σ SetM)]

omit [DecidableEq d.Ty] in
/-- The arguments a callee receives have the types of the call's. -/
theorem enterArgs_memTypes : ∀ (ass : List (List Attr)) (vs : List (DVal d)) {S : σ}
    {vs' : List (DVal d)} {S' : σ},
    enterArgs (m := StateT σ SetM) ass vs S (.ok (vs', S')) → vs'.map (·.1) = vs.map (·.1)
  | as :: ass, ⟨t, x⟩ :: vs, S, vs', S', h => by
    simp only [enterArgs] at h
    rcases (SetM.stateBind_apply _ _ _ _).1 h with ⟨y, S₁, -, h⟩ | ⟨_, _, h⟩
    · rcases (SetM.stateBind_apply _ _ _ _).1 h with ⟨ys, S₂, hys, h⟩ | ⟨_, _, h⟩
      · cases h
        simp only [List.map_cons, enterArgs_memTypes ass vs hys]
      · cases h
    · cases h
  | [], _, _, _, _, h => by cases h; rfl
  | _ :: _, [], _, _, _, h => by cases h; rfl

/-- The call's results have the types of the values its callee returns. -/
theorem leaveResults_memTypes : ∀ (ass : List (List Attr)) (slots : List (Option (DVal d)))
    (vs : List (DVal d)) {S : σ} {ws : List (DVal d)} {S' : σ},
    leaveResults (m := StateT σ SetM) ass slots vs S (.ok (ws, S')) → ws.map (·.1) = vs.map (·.1)
  | as :: ass, slots, ⟨t, x⟩ :: vs, S, ws, S', h => by
    simp only [leaveResults] at h
    rcases (SetM.stateBind_apply _ _ _ _).1 h with ⟨y, S₁, -, h⟩ | ⟨_, _, h⟩
    · rcases (SetM.stateBind_apply _ _ _ _).1 h with ⟨ys, S₂, hys, h⟩ | ⟨_, _, h⟩
      · cases h
        simp only [List.map_cons, leaveResults_memTypes ass _ vs hys]
      · cases h
    · cases h
  | [], _, _, _, _, _, h => by cases h; rfl
  | _ :: _, _, [], _, _, _, h => by cases h; rfl

namespace HooksHaveOutcome

variable (hk : HooksHaveOutcome σ d)
include hk

omit [DecidableEq d.Ty] in
/-- Making a call's result slots has an outcome from any state. -/
theorem resultSlots : ∀ (ass : List (List Attr)) (ts : List d.Ty),
    HasOutcome (Koan.resultSlots (m := StateT σ SetM) ass ts)
  | as :: ass, t :: ts => by
    simp only [Koan.resultSlots]
    exact HasOutcome.bind (hk.1 as t) fun _ =>
      HasOutcome.bind (resultSlots ass ts) fun _ => HasOutcome.pure _
  | [], _ => HasOutcome.pure _
  | _ :: _, [] => HasOutcome.pure _

omit [DecidableEq d.Ty] in
/-- Giving a callee its arguments has an outcome from any state. -/
theorem enterArgs : ∀ (ass : List (List Attr)) (vs : List (DVal d)),
    HasOutcome (Koan.enterArgs (m := StateT σ SetM) ass vs)
  | as :: ass, ⟨t, x⟩ :: vs => by
    simp only [Koan.enterArgs]
    exact HasOutcome.bind (hk.2.1 as t x) fun _ =>
      HasOutcome.bind (enterArgs ass vs) fun _ => HasOutcome.pure _
  | [], _ => HasOutcome.pure _
  | _ :: _, [] => HasOutcome.pure _

/-- Giving a call its results has an outcome from any state. -/
theorem leaveResults : ∀ (ass : List (List Attr)) (slots : List (Option (DVal d)))
    (vs : List (DVal d)), HasOutcome (Koan.leaveResults (m := StateT σ SetM) ass slots vs)
  | as :: ass, slots, ⟨t, x⟩ :: vs => by
    simp only [Koan.leaveResults]
    exact HasOutcome.bind (hk.2.2 as t _ x) fun _ =>
      HasOutcome.bind (leaveResults ass slots.tail vs) fun _ => HasOutcome.pure _
  | [], _, _ => HasOutcome.pure _
  | _ :: _, _, [] => HasOutcome.pure _

end HooksHaveOutcome

section

variable {α : Type} [HRefinement σ σ] {r : α → α → Prop} {c c' : StateT σ SetM α} {S S' : σ}

omit [DecidableEq d.Ty] [DialectSignature d] [DialectDenote d (StateT σ SetM)] in
/-- UB of a computation that refines another, from states that refine the
other's, is UB of the other. -/
theorem StateRefinedBy.of_ub (h : StateRefinedBy r c c') (hS : S ⊑ S') {r' : String}
    (he : c' S' (.ub r')) : ∃ r₀, c S (.ub r₀) := by
  obtain ⟨e₀, he₀, hle⟩ := h S S' hS _ he
  cases e₀ with
  | ok _ => exact absurd hle id
  | ub r₀ => exact ⟨r₀, he₀⟩

omit [DecidableEq d.Ty] [DialectSignature d] [DialectDenote d (StateT σ SetM)] in
/-- A result of a computation that refines another, from states that refine
the other's, is allowed by the other: UB, or a related result with a state
that the first's refines. -/
theorem StateRefinedBy.of_ok (h : StateRefinedBy r c c') (hS : S ⊑ S') {a' : α} {T' : σ}
    (he : c' S' (.ok (a', T'))) :
    (∃ r₀, c S (.ub r₀)) ∨ ∃ a T, c S (.ok (a, T)) ∧ r a a' ∧ T ⊑ T' := by
  obtain ⟨e₀, he₀, hle⟩ := h S S' hS _ he
  cases e₀ with
  | ok p => exact .inr ⟨p.1, p.2, he₀, hle⟩
  | ub r₀ => exact .inl ⟨r₀, he₀⟩

end

namespace HooksStateMonotone

variable [HRefinement σ σ] [TyRefinement d.Ty] (hm : HooksStateMonotone σ d)
include hm

omit [DecidableEq d.Ty] in
/-- From states that refine others, the slots a call makes are slots it
may make from the others. -/
theorem resultSlots : ∀ (ass : List (List Attr)) (ts : List d.Ty),
    StateRefinedBy Eq (Koan.resultSlots (m := StateT σ SetM) ass ts)
      (Koan.resultSlots (m := StateT σ SetM) ass ts)
  | as :: ass, t :: ts => by
    simp only [Koan.resultSlots]
    exact StateRefinedBy.bind (hm.1 as t) fun _ _ ho => ho ▸
      StateRefinedBy.bind (resultSlots ass ts) fun _ _ hos => hos ▸ StateRefinedBy.pure rfl
  | [], _ => StateRefinedBy.pure rfl
  | _ :: _, [] => StateRefinedBy.pure rfl

omit [DecidableEq d.Ty] in
/-- Giving a callee arguments that refine others refines giving it those
others. -/
theorem enterArgs : ∀ (ass : List (List Attr)) {vs vs' : List (DVal d)}, vs ⊑ vs' →
    StateRefinedBy (· ⊑ ·) (Koan.enterArgs (m := StateT σ SetM) ass vs)
      (Koan.enterArgs (m := StateT σ SetM) ass vs')
  | [], _, _, h => StateRefinedBy.pure h
  | _ :: _, [], [], _ => StateRefinedBy.pure trivial
  | as :: ass, ⟨t, x⟩ :: vs, ⟨t', x'⟩ :: vs', ⟨⟨htt, hx⟩, hvs⟩ => by
    cases htt
    simp only [Koan.enterArgs]
    exact StateRefinedBy.bind (hm.2.1 as t x x' hx) fun _ _ hy =>
      StateRefinedBy.bind (enterArgs ass hvs) fun _ _ hys => StateRefinedBy.pure ⟨⟨rfl, hy⟩, hys⟩
  | _ :: _, [], _ :: _, h | _ :: _, _ :: _, [], h => h.elim

/-- Giving a call results that refine others, with the same slots, refines
giving it those others. -/
theorem leaveResults : ∀ (ass : List (List Attr)) (slots : List (Option (DVal d)))
    {vs vs' : List (DVal d)}, vs ⊑ vs' →
    StateRefinedBy (· ⊑ ·) (Koan.leaveResults (m := StateT σ SetM) ass slots vs)
      (Koan.leaveResults (m := StateT σ SetM) ass slots vs')
  | [], _, _, _, h => StateRefinedBy.pure h
  | _ :: _, _, [], [], _ => StateRefinedBy.pure trivial
  | as :: ass, slots, ⟨t, x⟩ :: vs, ⟨t', x'⟩ :: vs', ⟨⟨htt, hx⟩, hvs⟩ => by
    cases htt
    simp only [Koan.leaveResults]
    exact StateRefinedBy.bind (hm.2.2 as t _ x x' hx) fun _ _ hy =>
      StateRefinedBy.bind (leaveResults ass slots.tail hvs) fun _ _ hys =>
        StateRefinedBy.pure ⟨⟨rfl, hy⟩, hys⟩
  | _ :: _, _, [], _ :: _, h | _ :: _, _, _ :: _, [], h => h.elim

end HooksStateMonotone

/-! # A call -/

variable {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem]
  [DialectDenote d (StateT (Memories Mem unit) SetM)]
  {run : Func d → Env d → List (Operation d) →
    ExceptT Stuck (StateT (Memories Mem unit) SetM) (Result (List (DVal d) × Nat))}
  {g : Func d} {args : List (DVal d)} {body : List (Operation d)}

/-- No path of a call with memory, once its callee is entered, is stuck
when no path of its callee's body is, on any arguments of the call's types
and from any memories. -/
theorem NoStuck.fromState_callBody
    (h : ∀ (args' : List (DVal d)) (S : Memories Mem unit), args'.map (·.1) = args.map (·.1) →
      NoStuck (fromState (run g (g.bindParams args') body) S))
    (S : Memories Mem unit) : NoStuck (fromState (Func.callBody run g args body) S) := by
  rw [Func.callBody]
  refine NoStuck.fromState_bind (NoStuck.fromState_lift _ _) fun _ S₁ _ => ?_
  rw [fromState_inFrame]
  refine NoStuck.map _ (NoStuck.fromState_bind (NoStuck.fromState_lift _ _) fun a S₂ ha => ?_)
  refine NoStuck.fromState_bind (h a S₂ (enterArgs_memTypes _ _ (fromState_lift_ok ha)))
    fun r _ _ => ?_
  match r with
  | .fuelExhausted => rw [fromState_pure]; exact NoStuck.pure'
  | .ret _ =>
    exact NoStuck.fromState_bind (NoStuck.fromState_lift _ _) fun _ _ _ => by
      rw [fromState_pure]; exact NoStuck.pure'

/-- A call with memory, once its callee is entered, has a path from any
memories when its hooks have an outcome from any memories and its callee's
body has a path on any arguments of the call's types, from any memories. -/
theorem HasPath.fromState_callBody (hk : HooksHaveOutcome (Memories Mem unit) d)
    (h : ∀ (args' : List (DVal d)) (S : Memories Mem unit), args'.map (·.1) = args.map (·.1) →
      HasPath (fromState (run g (g.bindParams args') body) S))
    (S : Memories Mem unit) : HasPath (fromState (Func.callBody run g args body) S) := by
  rw [Func.callBody]
  refine HasPath.fromState_bind (HasPath.fromState_lift (hk.resultSlots _ _ S))
    fun _ S₁ _ => ?_
  rw [fromState_inFrame]
  refine HasPath.map _ (HasPath.fromState_bind (HasPath.fromState_lift (hk.enterArgs _ _ _))
    fun a S₂ ha => ?_)
  refine HasPath.fromState_bind (h a S₂ (enterArgs_memTypes _ _ (fromState_lift_ok ha)))
    fun r _ _ => ?_
  match r with
  | .fuelExhausted => rw [fromState_pure]; exact HasPath.pure'
  | .ret _ =>
    exact HasPath.fromState_bind (HasPath.fromState_lift (hk.leaveResults _ _ _ _))
      fun _ _ _ => by rw [fromState_pure]; exact HasPath.pure'

/-- A call with memory, once its callee is entered, returns values of the
types `ts` when its callee's body does, on any arguments. -/
theorem MemReturnsTypes.callBody {ts : List d.Ty}
    (h : ∀ args' : List (DVal d), MemReturnsTypes ts (run g (g.bindParams args') body)) :
    MemReturnsTypes ts (Func.callBody run g args body) := by
  rw [Func.callBody]
  refine MemReturnsTypes.bind fun _ => MemReturnsTypes.inFrame (MemReturnsTypes.bind fun a => ?_)
  intro S vs k S' hk
  rw [fromState_bind] at hk
  rcases (run_bind _ _ _).1 hk with ⟨⟨r, S₃⟩, hr, hk⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩
  · match r, hr, hk with
    | .fuelExhausted, _, hk =>
      rw [fromState_pure] at hk
      exact nomatch (run_pure _ _).1 hk
    | .ret (vs₀, k₀), hr, hk =>
      rw [fromState_bind] at hk
      rcases (run_bind _ _ _).1 hk with ⟨⟨ws, S₄⟩, hw, hk⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩
      · rw [fromState_pure] at hk
        cases (run_pure _ _).1 hk
        exact (leaveResults_memTypes _ _ _ (fromState_lift_ok hw)).trans (h a _ _ _ _ hr)
      · cases he
      · cases he
  · cases he
  · cases he

omit [DecidableEq d.Ty] in
/-- No path of a tail call with memory, once its callee is entered, is
stuck when no path of its callee's body is, on any arguments of the call's
types and from any memories. -/
theorem NoStuck.fromState_tailBody
    (h : ∀ (args' : List (DVal d)) (S : Memories Mem unit), args'.map (·.1) = args.map (·.1) →
      NoStuck (fromState (run g (g.bindParams args') body) S))
    (S : Memories Mem unit) : NoStuck (fromState (Func.tailBody run g args body) S) := by
  rw [Func.tailBody, fromState_inTail]
  exact NoStuck.fromState_bind (NoStuck.fromState_lift _ _) fun a S₂ ha =>
    h a S₂ (enterArgs_memTypes _ _ (fromState_lift_ok ha))

omit [DecidableEq d.Ty] in
/-- A tail call with memory, once its callee is entered, has a path from
any memories when its hooks have an outcome from any memories and its
callee's body has a path on any arguments of the call's types, from any
memories. -/
theorem HasPath.fromState_tailBody (hk : HooksHaveOutcome (Memories Mem unit) d)
    (h : ∀ (args' : List (DVal d)) (S : Memories Mem unit), args'.map (·.1) = args.map (·.1) →
      HasPath (fromState (run g (g.bindParams args') body) S))
    (S : Memories Mem unit) : HasPath (fromState (Func.tailBody run g args body) S) := by
  rw [Func.tailBody, fromState_inTail]
  exact HasPath.fromState_bind (HasPath.fromState_lift (hk.enterArgs _ _ _)) fun a S₂ ha =>
    h a S₂ (enterArgs_memTypes _ _ (fromState_lift_ok ha))

end Koan
