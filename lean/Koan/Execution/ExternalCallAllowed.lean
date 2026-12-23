import Koan.Execution.ExternalCallPaths
import Koan.Execution.CallBodyAllowed
import Koan.Execution.EnvRefine

/-!
# A marked external call allows another

A call of a marked declaration runs in a frame of its own: its results'
slots, its entered arguments, the world's answer and the results that leave
the slots (`Func.extCallAwait`). When the places of a call are monotone, a
source call allows each path of a target's call on arguments that the
target's refine, from a traced state that the target's refines, when each of
the target's entries into the frame has a source entry with the same slots
whose arguments, acts and state the target's refine, and the world's answer
to the source's entry allows its answer to the target's
(`Func.extCallAwait_tAllowed`). The values that leave the slots are then
filled alike (`fillSlots_isRefinedBy`).
-/

namespace Koan

open Memory

variable {A : Type} [HRefinement A A] {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem]
  {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d]
  [DialectDenote d (TraceM (Step A) (TraceState Mem unit))] [TyRefinement d.Ty]

omit [DecidableEq d.Ty] [DialectSignature d] in
/-- Filling the same slots with values that refine others gives values that
refine the others filled, when every value refines itself. -/
theorem fillSlots_isRefinedBy (refl : ∀ vs : List (DVal d), vs ⊑ vs) :
    ∀ (slots : List (Option (DVal d))) {vs vs' : List (DVal d)}, vs ⊑ vs' →
      fillSlots slots vs ⊑ fillSlots slots vs'
  | [], _, _, _ => by simp only [fillSlots]; exact trivial
  | some v :: slots, _, _, h => by
    simp only [fillSlots]
    exact ⟨(refl [v]).1, fillSlots_isRefinedBy refl slots h⟩
  | none :: slots, [], [], _ => by simp only [fillSlots]; exact fillSlots_isRefinedBy refl slots trivial
  | none :: slots, _ :: _, _ :: _, h => by
    simp only [fillSlots]
    exact ⟨h.1, fillSlots_isRefinedBy refl slots h.2⟩
  | none :: _, [], _ :: _, h | none :: _, _ :: _, [], h => (h : False).elim

variable {apply : ExtRule d (Step A) Mem unit} {M M' : Module d} {e : Extern d} {rs ts : List d.Ty}

/-- A source call of the marked declaration `e` allows each path of the
target's, when the places of a call are monotone, each of the target's
entries into the frame has a source entry with the same slots that the
target's refines and that `P` relates to it, and the world's answer to each
source entry so related allows its answer to the target's. -/
theorem Func.extCallAwait_tAllowed (hm : HooksTraceMonotone (Step A) (TraceState Mem unit) d)
    (refl : ∀ vs : List (DVal d), vs ⊑ vs) (hmk : e.marked = true) {args args' : List (DVal d)}
    {s s' : TraceState Mem unit} (hS : s ⊑ s') {n : Nat}
    {ent : (N : Nat) → (k : Nat) → k ≤ N → Func d → List (DVal d) →
      BodyResult d (TraceM (Step A) (TraceState Mem unit))}
    {ent' : (k : Nat) → k ≤ n → Func d → List (DVal d) → BodyResult d (TraceM (Step A) (TraceState Mem unit))}
    (P : List (Option (DVal d)) → List (DVal d) → TraceState Mem unit → List (DVal d) →
      TraceState Mem unit → Prop)
    (before : ∀ slots t₁' s₁' a' t₂' s₂',
      resultSlots (m := TraceM (Step A) (TraceState Mem unit)) (padAttrs rs.length e.resultAttrs) rs s'
        (.ok (slots, t₁', s₁')) →
      enterArgs (m := TraceM (Step A) (TraceState Mem unit)) (Func.paramAttrsAll e.func) args'
        { s₁' with mem := s₁'.mem.enter } (.ok (a', t₂', s₂')) →
      ∃ t₁ s₁ a t₂ s₂,
        resultSlots (m := TraceM (Step A) (TraceState Mem unit)) (padAttrs rs.length e.resultAttrs) rs s
          (.ok (slots, t₁, s₁)) ∧
        enterArgs (m := TraceM (Step A) (TraceState Mem unit)) (Func.paramAttrsAll e.func) args
          { s₁ with mem := s₁.mem.enter } (.ok (a, t₂, s₂)) ∧
        t₁ ⊑ t₁' ∧ t₂ ⊑ t₂' ∧ P slots a s₂ a' s₂')
    (h : ∀ slots a s₂ a' s₂', P slots a s₂ a' s₂' → ∀ e₀,
      (apply M' e.name ts (hiddenSlots slots ++ a') (requestedResults rs slots) n ent').run s₂' e₀ →
      TAllowed (fun N => (apply M e.name ts (hiddenSlots slots ++ a) (requestedResults rs slots) N
        (ent N)).run s₂) e₀)
    (hargs : args ⊑ args')
    {e' : TraceEnd (Step A) (TraceState Mem unit) (Except Stuck (Result (List (DVal d) × Nat)))}
    (he' : (Func.extCallAwait M' apply e rs ts args' n ent').run s' e') :
    TAllowed (fun N => (Func.extCallAwait M apply e rs ts args N (ent N)).run s) e' := by
  have hl := hm.leaveExit (Q := False) (ass := padAttrs rs.length e.resultAttrs) fun h => h.elim
  have hsl := hm.resultSlots (padAttrs rs.length e.resultAttrs) rs s s' hS
  have path := fun {N : Nat} {E} (hE : Func.ExtCallPath apply M e rs ts args N (ent N) s E) =>
    (Func.extCallAwait_iff (M := M) (args := args) (n := N) (enter := ent N) (s := s) hmk).2 hE
  have ub : ∀ {N : Nat} {r : String} {mt mt' : List (Step A)},
      Func.ExtCallPath apply M e rs ts args N (ent N) s (.error (r, mt)) → List.IsRefinedPrefix mt mt' →
      TSomeUB (fun N => (Func.extCallAwait M apply e rs ts args N (ent N)).run s) mt' :=
    fun hN hp => ⟨_, _, _, path hN, Step.actsOf_isRefinedPrefix hp⟩
  have acts : ∀ {t t' mt mt' : List (Step A)}, t ⊑ t' →
      List.IsRefinedPrefix (Step.actsOf mt) (Step.actsOf mt') →
      List.IsRefinedPrefix (Step.actsOf (t ++ mt)) (Step.actsOf (t' ++ mt')) := fun ht hp => by
    rw [Step.actsOf_append, Step.actsOf_append]
    exact hp.append_left (Step.actsOf_isRefinedBy ht)
  cases (Func.extCallAwait_iff hmk).1 he' with
  | slotUB hs' =>
    obtain ⟨e₁, hs, hle₁⟩ := hsl _ hs'
    rcases e₁ with ⟨r₁, t₁⟩ | ⟨_, _, _⟩
    · exact ub (N := 0) (.slotUB hs) hle₁
    · exact hle₁.elim
  | enterUB hs' he'' =>
    obtain ⟨e₁, hs, hle₁⟩ := hsl _ hs'
    rcases e₁ with ⟨r₁, t₁⟩ | ⟨slots₁, t₁, s₁⟩
    · exact ub (N := 0) (.slotUB hs) (hle₁.append_right _)
    obtain ⟨rfl, ht₁, hs₁⟩ := hle₁
    obtain ⟨e₂, he, hle₂⟩ := hm.enterArgs (Func.paramAttrsAll e.func) hargs _ _
      (TraceState.IsRefinedBy.enter hs₁) _ he''
    rcases e₂ with ⟨r₂, t₂⟩ | ⟨_, _, _⟩
    · exact ub (N := 0) (.enterUB hs he) (List.IsRefinedPrefix.append_left ht₁ hle₂)
    · exact hle₂.elim
  | @answer slots t₁' s₁' a' t₂' s₂' e₀' hs' he'' hx' hne' =>
    obtain ⟨t₁, s₁, a, t₂, s₂, hs, he, ht₁, ht₂, hP⟩ := before _ _ _ _ _ _ hs' he''
    rcases e₀' with ⟨r, t₃'⟩ | ⟨y, t₃', s₃'⟩
    · obtain ⟨N, r₀, mt, hN, hp⟩ := h _ _ _ _ _ hP _ hx'
      exact ⟨N, r₀, t₁ ++ (t₂ ++ mt), path (.answer hs he hN fun _ _ _ h => nomatch h),
        acts ht₁ (acts ht₂ hp)⟩
    · rcases y with _ | (_ | ⟨_, _⟩) <;> first | trivial | exact absurd rfl (hne' _ _ _)
  | mistyped => trivial
  | @leaveUB slots t₁' s₁' a' t₂' s₂' vs' k t₃' s₃' r t hs' he'' hx' hty' hl' =>
    obtain ⟨t₁, s₁, a, t₂, s₂, hs, he, ht₁, ht₂, hP⟩ := before _ _ _ _ _ _ hs' he''
    rcases h _ _ _ _ _ hP _ hx' with ⟨N, r₀, mt, hN, hp⟩ | ⟨N, vs, k₀, mt, s₃, hN, hvs, hmt, hs₃⟩
    · refine ⟨N, r₀, t₁ ++ (t₂ ++ mt), path (.answer hs he hN fun _ _ _ h => nomatch h),
        acts ht₁ (acts ht₂ ?_)⟩
      rw [Step.actsOf_append]
      exact hp.append_right _
    have hty : vs.map (·.1) = requestedResults rs slots := by
      rw [DVals.types_eq_of_isRefinedBy hvs, hty']
    obtain ⟨e₄, hl₄, hle₄⟩ := hl slots (fillSlots_isRefinedBy refl slots hvs) _ _ (.inl hs₃) _ hl'
    rcases e₄ with ⟨r₄, t₄⟩ | ⟨_, _, _⟩
    · refine ⟨N, r₄, t₁ ++ (t₂ ++ (mt ++ t₄)), path (.leaveUB hs he hN hty hl₄),
        acts ht₁ (acts ht₂ ?_)⟩
      rw [Step.actsOf_append, Step.actsOf_append]
      exact (Step.actsOf_isRefinedPrefix hle₄).append_left hmt
    · exact hle₄.elim
  | @ret slots t₁' s₁' a' t₂' s₂' vs' k t₃' s₃' ws' t₄' s₄' hs' he'' hx' hty' hl' =>
    obtain ⟨t₁, s₁, a, t₂, s₂, hs, he, ht₁, ht₂, hP⟩ := before _ _ _ _ _ _ hs' he''
    rcases h _ _ _ _ _ hP _ hx' with ⟨N, r₀, mt, hN, hp⟩ | ⟨N, vs, k₀, mt, s₃, hN, hvs, hmt, hs₃⟩
    · refine .inl ⟨N, r₀, t₁ ++ (t₂ ++ mt), path (.answer hs he hN fun _ _ _ h => nomatch h),
        acts ht₁ (acts ht₂ ?_)⟩
      rw [Step.actsOf_append]
      exact hp.append_right _
    have hty : vs.map (·.1) = requestedResults rs slots := by
      rw [DVals.types_eq_of_isRefinedBy hvs, hty']
    obtain ⟨e₄, hl₄, hle₄⟩ := hl slots (fillSlots_isRefinedBy refl slots hvs) _ _ (.inl hs₃) _ hl'
    rcases e₄ with ⟨r₄, t₄⟩ | ⟨ws, t₄, s₄⟩
    · refine .inl ⟨N, r₄, t₁ ++ (t₂ ++ (mt ++ t₄)), path (.leaveUB hs he hN hty hl₄),
        acts ht₁ (acts ht₂ ?_)⟩
      rw [Step.actsOf_append, Step.actsOf_append]
      exact (Step.actsOf_isRefinedPrefix hle₄).append_left hmt
    obtain ⟨hws, ht₄, hs₄⟩ := hle₄
    refine .inr ⟨N, ws, k₀, t₁ ++ (t₂ ++ (mt ++ t₄)), _, path (.ret hs he hN hty hl₄), hws, ?_, hs₄⟩
    simp only [Step.actsOf_append]
    exact List.IsRefinedBy.append (Step.actsOf_isRefinedBy ht₁) (List.IsRefinedBy.append
      (Step.actsOf_isRefinedBy ht₂) (List.IsRefinedBy.append hmt (Step.actsOf_isRefinedBy ht₄)))

end Koan
