import Koan.Execution.CallBodyPaths
import Koan.Execution.TraceEntersAllowed
import Koan.Execution.TraceExitAllowed

/-!
# A call's body allows another, whatever runs its ops

`Func.traceCall_tAllowed` and `Func.traceTail_tAllowed`
(`Koan.Execution.TraceExitAllowed`) compare two traced calls once their
callees are entered: when the places of a call are monotone, a call allows
another if its callee's ops, from each of its entries, allow the other's
from each entry that refines it, with traced states compared as they are
or, with the default at the callee's places, once the frame is left.
Nothing in that comparison
reads how the ops run, so it holds for any run of them
(`Func.callBody_tAllowed`, `Func.tailBody_tAllowed`), such as a run with
callbacks, whose ops run by its own protocol. A run allows what a run with
fewer paths allows (`TAllowed.mono`, `TAllowedExit.mono`).

So too for one entry: when the places of a call are monotone, a call's entry
on arguments and from a traced state that refine others is allowed by its
entry on those others, by UB of the call, whatever runs its ops, or by an
entry whose acts, traced state and callee's environment the entry's refine
(`Func.TEnters.allowedBody`, `Func.TTailEnters.allowedBody`), as
`Func.TEnters.allowed` says of traced calls.
-/

namespace Koan

open Memory

variable {A : Type} [HRefinement A A] {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem]
  {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d]
  [DialectDenote d (TraceM (Step A) (TraceState Mem unit))] [TyRefinement d.Ty]

section

variable {V : Type} [HRefinement V V]
  {src c : Nat → Paths (TraceEnd (Step A) (TraceState Mem unit) (Except Stuck (Result (V × Nat))))}

omit [DecidableEq d.Ty] [DialectSignature d] [TyDenote d.Ty]
  [DialectDenote d (TraceM (Step A) (TraceState Mem unit))] [TyRefinement d.Ty] in
/-- A path that a run allows, a run with each of its paths that end allows
too. -/
theorem TAllowed.mono (hc : ∀ N x, TraceEnd.Done x → c N x → src N x)
    {e' : TraceEnd (Step A) (TraceState Mem unit) (Except Stuck (Result (V × Nat)))} :
    TAllowed c e' → TAllowed src e' := by
  have ub : ∀ {mt'}, TSomeUB c mt' → TSomeUB src mt' := fun ⟨N, r, mt, h, hle⟩ =>
    ⟨N, r, mt, hc N (.error (r, mt)) (by exact trivial) h, hle⟩
  rcases e' with ⟨_, _⟩ | ⟨_ | (⟨_, _⟩ | _), _, _⟩
  · exact ub
  · exact fun _ => trivial
  · rintro (h | ⟨N, v, i, mt, s, h, hv, hmt, hs⟩)
    · exact .inl (ub h)
    · exact .inr ⟨N, v, i, mt, s, hc N _ (by exact trivial) h, hv, hmt, hs⟩
  · exact fun _ => trivial

omit [DecidableEq d.Ty] [DialectSignature d] [TyDenote d.Ty]
  [DialectDenote d (TraceM (Step A) (TraceState Mem unit))] [TyRefinement d.Ty] in
/-- And so for a path allowed once the innermost frame is left. -/
theorem TAllowedExit.mono {Q : Prop} (hc : ∀ N x, TraceEnd.Done x → c N x → src N x)
    {e' : TraceEnd (Step A) (TraceState Mem unit) (Except Stuck (Result (V × Nat)))} :
    TAllowedExit Q c e' → TAllowedExit Q src e' := by
  have ub : ∀ {mt'}, TSomeUB c mt' → TSomeUB src mt' := fun ⟨N, r, mt, h, hle⟩ =>
    ⟨N, r, mt, hc N (.error (r, mt)) (by exact trivial) h, hle⟩
  rcases e' with ⟨_, _⟩ | ⟨_ | (⟨_, _⟩ | _), _, _⟩
  · exact ub
  · exact fun _ => trivial
  · rintro (h | ⟨N, v, i, mt, s, h, hv, hmt, hs⟩)
    · exact .inl (ub h)
    · exact .inr ⟨N, v, i, mt, s, hc N _ (by exact trivial) h, hv, hmt, hs⟩
  · exact fun _ => trivial

end

/-- A path of a call's body in the target, done, is allowed by the call's
body in the source, on arguments that the target's refine and from a
traced state that the target's refines, when the places of a call are
monotone, and each path of the target's callee's ops is allowed by the
source's once the innermost frame is left, from each pair of entries whose
source refines the target: the call leaves it. -/
theorem Func.callBody_tAllowed (hm : HooksTraceMonotone (Step A) (TraceState Mem unit) d)
    {Q : Prop} {run : Nat → Func d → Env d → List (Operation d) → ExceptT Stuck (TraceM (Step A) (TraceState Mem unit)) (Result (List (DVal d) × Nat))}
    {run' : Func d → Env d → List (Operation d) → ExceptT Stuck (TraceM (Step A) (TraceState Mem unit)) (Result (List (DVal d) × Nat))}
    {g : Func d} (hQ : Q → g.HooksDefaultAt (TraceM (Step A) (TraceState Mem unit)))
    {args args' : List (DVal d)}
    {body : List (Operation d)} {s s' : TraceState Mem unit} (hargs : args ⊑ args') (hS : s ⊑ s')
    (h : ∀ t u env t' u' env', Func.TEnters (Step A) g args s t u env →
      Func.TEnters (Step A) g args' s' t' u' env' → env.IsRefinedBy env' → u ⊑ u' → ∀ e₀,
      (run' g env' body).run u' e₀ →
      TAllowedExit Q (fun N => (run N g env body).run u) e₀)
    {e' : TraceEnd (Step A) (TraceState Mem unit) (Except Stuck (Result (List (DVal d) × Nat)))}
    (he' : (Func.callBody run' g args' body).run s' e') :
    TAllowed (fun N => (Func.callBody (run N) g args body).run s) e' := by
  have hl := hm.leaveExit (Q := Q) (ass := g.resultAttrsAll) fun h => (hQ h).leaveResult
  have h := fun {slots t₁ s₁ a t₂ s₂ slots' t₁' s₁' a' t₂' s₂'}
      (hs : resultSlots (m := TraceM (Step A) (TraceState Mem unit)) g.resultAttrsAll g.results s
        (.ok (slots, t₁, s₁)))
      (he : enterArgs (m := TraceM (Step A) (TraceState Mem unit)) g.paramAttrsAll args
        { s₁ with mem := s₁.mem.enter } (.ok (a, t₂, s₂)))
      (hs' : resultSlots (m := TraceM (Step A) (TraceState Mem unit)) g.resultAttrsAll g.results s'
        (.ok (slots', t₁', s₁')))
      (he' : enterArgs (m := TraceM (Step A) (TraceState Mem unit)) g.paramAttrsAll args'
        { s₁' with mem := s₁'.mem.enter } (.ok (a', t₂', s₂'))) (ha : a ⊑ a') (hs₂ : s₂ ⊑ s₂') =>
    h _ _ _ _ _ _ ⟨slots, t₁, s₁, a, t₂, hs, he, rfl, rfl⟩ ⟨slots', t₁', s₁', a', t₂', hs', he', rfl, rfl⟩
      (Env.isRefinedBy_bindParams g ha) hs₂
  have hsl := hm.resultSlots g.resultAttrsAll g.results s s' hS
  -- UB of the source at some budget, after acts that a target's prefix
  -- first shows, refined.
  have ub : ∀ {N : Nat} {r : String} {mt mt' : List (Step A)},
      (Func.callBody (run N) g args body).run s (.error (r, mt)) → List.IsRefinedPrefix mt mt' →
      TSomeUB (fun N => (Func.callBody (run N) g args body).run s) mt' :=
    fun hN hp => ⟨_, _, _, hN, Step.actsOf_isRefinedPrefix hp⟩
  have acts : ∀ {t t' mt mt' : List (Step A)}, t ⊑ t' →
      List.IsRefinedPrefix (Step.actsOf mt) (Step.actsOf mt') →
      List.IsRefinedPrefix (Step.actsOf (t ++ mt)) (Step.actsOf (t' ++ mt')) := fun ht hp => by
    rw [Step.actsOf_append, Step.actsOf_append]
    exact hp.append_left (Step.actsOf_isRefinedBy ht)
  -- The places before the callee's ops, in step: UB of the source's first,
  -- or the same slots and arguments that the target's refine.
  have before : ∀ {slots : List (Option (DVal d))} {t₁' : List (Step A)} {s₁' : TraceState Mem unit}
      {a' : List (DVal d)} {t₂' : List (Step A)} {s₂' : TraceState Mem unit} (rest : List (Step A)),
      resultSlots (m := TraceM (Step A) (TraceState Mem unit)) g.resultAttrsAll g.results s'
        (.ok (slots, t₁', s₁')) →
      enterArgs (m := TraceM (Step A) (TraceState Mem unit)) g.paramAttrsAll args'
        { s₁' with mem := s₁'.mem.enter } (.ok (a', t₂', s₂')) →
      TSomeUB (fun N => (Func.callBody (run N) g args body).run s) (t₁' ++ (t₂' ++ rest)) ∨
      ∃ t₁ s₁ a t₂ s₂, resultSlots (m := TraceM (Step A) (TraceState Mem unit)) g.resultAttrsAll
          g.results s (.ok (slots, t₁, s₁)) ∧
        enterArgs (m := TraceM (Step A) (TraceState Mem unit)) g.paramAttrsAll args
          { s₁ with mem := s₁.mem.enter } (.ok (a, t₂, s₂)) ∧
        t₁ ⊑ t₁' ∧ a ⊑ a' ∧ t₂ ⊑ t₂' ∧ s₂ ⊑ s₂' := by
    intro slots t₁' s₁' a' t₂' s₂' rest hs' he''
    obtain ⟨e₁, hs, hle₁⟩ := hsl _ hs'
    rcases e₁ with ⟨r₁, t₁⟩ | ⟨slots₁, t₁, s₁⟩
    · exact .inl (ub (N := 0) (Func.callBody_iff.2 (.slotUB hs)) (hle₁.append_right _))
    obtain ⟨rfl, ht₁, hs₁⟩ := hle₁
    obtain ⟨e₂, he, hle₂⟩ := hm.enterArgs g.paramAttrsAll hargs _ _
      (TraceState.IsRefinedBy.enter hs₁) _ he''
    rcases e₂ with ⟨r₂, t₂⟩ | ⟨a, t₂, s₂⟩
    · exact .inl (ub (N := 0) (Func.callBody_iff.2 (.enterUB hs he))
        (List.IsRefinedPrefix.append_left ht₁ (hle₂.append_right _)))
    obtain ⟨ha, ht₂, hs₂⟩ := hle₂
    exact .inr ⟨t₁, s₁, a, t₂, s₂, hs, he, ht₁, ha, ht₂, hs₂⟩
  cases Func.callBody_iff.1 he' with
  | slotUB hs' =>
    obtain ⟨e₁, hs, hle₁⟩ := hsl _ hs'
    rcases e₁ with ⟨r₁, t₁⟩ | ⟨_, _, _⟩
    · exact ub (N := 0) (Func.callBody_iff.2 (.slotUB hs)) hle₁
    · exact hle₁.elim
  | enterUB hs' he'' =>
    obtain ⟨e₁, hs, hle₁⟩ := hsl _ hs'
    rcases e₁ with ⟨r₁, t₁⟩ | ⟨slots₁, t₁, s₁⟩
    · exact ub (N := 0) (Func.callBody_iff.2 (.slotUB hs)) (hle₁.append_right _)
    obtain ⟨rfl, ht₁, hs₁⟩ := hle₁
    obtain ⟨e₂, he, hle₂⟩ := hm.enterArgs g.paramAttrsAll hargs _ _
      (TraceState.IsRefinedBy.enter hs₁) _ he''
    rcases e₂ with ⟨r₂, t₂⟩ | ⟨_, _, _⟩
    · exact ub (N := 0) (Func.callBody_iff.2 (.enterUB hs he)) (List.IsRefinedPrefix.append_left ht₁ hle₂)
    · exact hle₂.elim
  | @body slots t₁' s₁' a' t₂' s₂' e₁' hs' he'' hr' hne₁' =>
    rcases e₁' with ⟨r, t₃'⟩ | ⟨y, t₃', s₃'⟩
    · rcases before t₃' hs' he'' with hu | ⟨t₁, s₁, a, t₂, s₂, hs, he, ht₁, ha, ht₂, hs₂⟩
      · exact hu
      obtain ⟨N, r₀, mt, hN, hp⟩ := h hs he hs' he'' ha hs₂ _ hr'
      exact ⟨N, r₀, t₁ ++ (t₂ ++ mt), Func.callBody_iff.2 (.body hs he hN fun _ _ _ h => nomatch h),
        acts ht₁ (acts ht₂ hp)⟩
    · rcases y with _ | (_ | ⟨_, _⟩) <;> first | trivial | exact absurd rfl (hne₁' _ _ _)
  | @leaveUB slots t₁' s₁' a' t₂' s₂' vs' k t₃' s₃' r t hs' he'' hr' hl' =>
    rcases before (t₃' ++ t) hs' he'' with hu | ⟨t₁, s₁, a, t₂, s₂, hs, he, ht₁, ha, ht₂, hs₂⟩
    · exact hu
    rcases h hs he hs' he'' ha hs₂ _ hr' with ⟨N, r₀, mt, hN, hp⟩ | ⟨N, vs, k₀, mt, s₃, hN, hvs, hmt, hs₃⟩
    · refine ⟨N, r₀, t₁ ++ (t₂ ++ mt), Func.callBody_iff.2 (.body hs he hN fun _ _ _ h => nomatch h),
        acts ht₁ (acts ht₂ ?_)⟩
      rw [Step.actsOf_append]
      exact hp.append_right _
    obtain ⟨e₄, hl, hle₄⟩ := hl slots hvs _ _ hs₃ _ hl'
    rcases e₄ with ⟨r₄, t₄⟩ | ⟨_, _, _⟩
    · refine ⟨N, r₄, t₁ ++ (t₂ ++ (mt ++ t₄)), Func.callBody_iff.2 (.leaveUB hs he hN hl),
        acts ht₁ (acts ht₂ ?_)⟩
      rw [Step.actsOf_append, Step.actsOf_append]
      exact (Step.actsOf_isRefinedPrefix hle₄).append_left hmt
    · exact hle₄.elim
  | @ret slots t₁' s₁' a' t₂' s₂' vs' k t₃' s₃' ws' t₄' s₄' hs' he'' hr' hl' =>
    rcases before (t₃' ++ t₄') hs' he'' with hu | ⟨t₁, s₁, a, t₂, s₂, hs, he, ht₁, ha, ht₂, hs₂⟩
    · exact .inl hu
    rcases h hs he hs' he'' ha hs₂ _ hr' with ⟨N, r₀, mt, hN, hp⟩ | ⟨N, vs, k₀, mt, s₃, hN, hvs, hmt, hs₃⟩
    · refine .inl ⟨N, r₀, t₁ ++ (t₂ ++ mt),
        Func.callBody_iff.2 (.body hs he hN fun _ _ _ h => nomatch h), acts ht₁ (acts ht₂ ?_)⟩
      rw [Step.actsOf_append]
      exact hp.append_right _
    obtain ⟨e₄, hl, hle₄⟩ := hl slots hvs _ _ hs₃ _ hl'
    rcases e₄ with ⟨r₄, t₄⟩ | ⟨ws, t₄, s₄⟩
    · refine .inl ⟨N, r₄, t₁ ++ (t₂ ++ (mt ++ t₄)), Func.callBody_iff.2 (.leaveUB hs he hN hl),
        acts ht₁ (acts ht₂ ?_)⟩
      rw [Step.actsOf_append, Step.actsOf_append]
      exact (Step.actsOf_isRefinedPrefix hle₄).append_left hmt
    obtain ⟨hws, ht₄, hs₄⟩ := hle₄
    refine .inr ⟨N, ws, k₀, t₁ ++ (t₂ ++ (mt ++ t₄)), _, Func.callBody_iff.2 (.ret hs he hN hl),
      hws, ?_, hs₄⟩
    simp only [Step.actsOf_append]
    exact List.IsRefinedBy.append (Step.actsOf_isRefinedBy ht₁) (List.IsRefinedBy.append
      (Step.actsOf_isRefinedBy ht₂) (List.IsRefinedBy.append hmt (Step.actsOf_isRefinedBy ht₄)))

omit [DecidableEq d.Ty] in
/-- Each return and UB of a tail call's body in the target is allowed by
the source's, once the innermost frame is left, on arguments that the
target's refine and from a traced state that the target's refines, when a
call's places are monotone in the traced layer, and the callee's ops from
each entry of the source's allow those of each of the target's entries
that it refines. -/
theorem Func.tailBody_tAllowed (hm : HooksTraceMonotone (Step A) (TraceState Mem unit) d)
    {Q : Prop} {run : Nat → Func d → Env d → List (Operation d) → ExceptT Stuck (TraceM (Step A) (TraceState Mem unit)) (Result (List (DVal d) × Nat))}
    {run' : Func d → Env d → List (Operation d) → ExceptT Stuck (TraceM (Step A) (TraceState Mem unit)) (Result (List (DVal d) × Nat))}
    {g : Func d} {args args' : List (DVal d)}
    {body : List (Operation d)} {s s' : TraceState Mem unit} (hargs : args ⊑ args') (hS : s ⊑ s')
    (h : ∀ t u env t' u' env', Func.TTailEnters (Step A) g args s t u env →
      Func.TTailEnters (Step A) g args' s' t' u' env' → env.IsRefinedBy env' → u ⊑ u' → ∀ e₀,
      (run' g env' body).run u' e₀ →
      TAllowedExit Q (fun N => (run N g env body).run u) e₀)
    {e' : TraceEnd (Step A) (TraceState Mem unit) (Except Stuck (Result (List (DVal d) × Nat)))}
    (he' : (Func.tailBody run' g args' body).run s' e') :
    TAllowedExit Q (fun N => (Func.tailBody (run N) g args body).run s) e' := by
  have hs₀ := TraceState.IsRefinedBy.enter (TraceState.IsRefinedBy.exit hS)
  rcases Func.tailBody_iff.1 he' with ⟨r, t, hu', rfl⟩ | ⟨a', t₁', s₁', e₁', hen', hr', rfl⟩
  · obtain ⟨e₁, he, hle⟩ := hm.enterArgs g.paramAttrsAll hargs _ _ hs₀ _ hu'
    rcases e₁ with ⟨r₁, t₁⟩ | ⟨_, _, _⟩
    · exact ⟨0, r₁, t₁, Func.tailBody_iff.2 (.inl ⟨r₁, t₁, he, rfl⟩), Step.actsOf_isRefinedPrefix hle⟩
    · exact hle.elim
  · obtain ⟨e₁, he, hle⟩ := hm.enterArgs g.paramAttrsAll hargs _ _ hs₀ _ hen'
    rcases e₁ with ⟨r₁, t₁⟩ | ⟨a, t₁, s₁⟩
    · refine TAllowedExit.of_someUB ⟨0, r₁, t₁, Func.tailBody_iff.2 (.inl ⟨r₁, t₁, he, rfl⟩), ?_⟩
      rw [TraceEnd.trace_after]
      exact Step.actsOf_isRefinedPrefix (hle.append_right _)
    obtain ⟨ha, ht₁, hs₁⟩ := hle
    exact TAllowedExit.after (Step.actsOf_isRefinedBy ht₁)
      (fun N x _ hx => Func.tailBody_iff.2 (.inr ⟨a, t₁, s₁, x, he, hx, rfl⟩))
      (h t₁ s₁ (g.bindParams a) t₁' s₁' (g.bindParams a') ⟨a, he, rfl⟩ ⟨a', hen', rfl⟩
        (Env.isRefinedBy_bindParams g ha) hs₁ _ hr')

/-- A call's entry on arguments and from a traced state that refine others is
allowed by its entry on those others: by UB of the call's body, whatever
runs its callee's ops and on every entry block, after acts that the entry's
first refine; or by an entry whose acts, traced state and callee's
environment the entry's refine. -/
theorem Func.TEnters.allowedBody (hm : HooksTraceMonotone (Step A) (TraceState Mem unit) d)
    {g : Func d} {args args' : List (DVal d)} {s s' : TraceState Mem unit}
    (ha : args ⊑ args') (hs : s ⊑ s') {t' : List (Step A)} {s₁' : TraceState Mem unit} {env' : Env d}
    (hE' : Func.TEnters (Step A) g args' s' t' s₁' env') :
    (∃ r t, (∀ (run : Func d → Env d → List (Operation d) →
        ExceptT Stuck (TraceM (Step A) (TraceState Mem unit)) (Result (List (DVal d) × Nat))) body,
      (Func.callBody run g args body).run s (.error (r, t))) ∧
      List.IsRefinedPrefix t t') ∨
    ∃ t s₁ env, Func.TEnters (Step A) g args s t s₁ env ∧ t ⊑ t' ∧ s₁ ⊑ s₁' ∧
      env.IsRefinedBy env' := by
  obtain ⟨slots', t₁', s₂', args₁', t₂', hs', he', rfl, rfl⟩ := hE'
  obtain ⟨e₁, hs₁, hal₁⟩ := hm.resultSlots _ _ s s' hs _ hs'
  rcases e₁ with ⟨r, t₁⟩ | ⟨slots, t₁, s₂⟩
  · exact .inl ⟨r, t₁, fun run body => Func.callBody_iff.2 (.slotUB hs₁), hal₁.append_right _⟩
  obtain ⟨rfl, ht₁, hs₂⟩ := hal₁
  obtain ⟨e₂, he₂, hal₂⟩ := hm.enterArgs _ ha _ _ (TraceState.IsRefinedBy.enter hs₂) _ he'
  rcases e₂ with ⟨r, t₂⟩ | ⟨args₁, t₂, s₃⟩
  · exact .inl ⟨r, t₁ ++ t₂, fun run body => Func.callBody_iff.2 (.enterUB hs₁ he₂),
      List.IsRefinedPrefix.append_left ht₁ hal₂⟩
  obtain ⟨hargs₁, ht₂, hs₃⟩ := hal₂
  exact .inr ⟨_, _, _, ⟨slots, t₁, s₂, args₁, t₂, hs₁, he₂, rfl, rfl⟩,
    List.IsRefinedBy.append ht₁ ht₂, hs₃, Env.isRefinedBy_bindParams g hargs₁⟩

omit [DecidableEq d.Ty] in
/-- And so is a tail call's entry, by UB of the tail call's body or by an
entry. -/
theorem Func.TTailEnters.allowedBody (hm : HooksTraceMonotone (Step A) (TraceState Mem unit) d)
    {g : Func d} {args args' : List (DVal d)} {s s' : TraceState Mem unit}
    (ha : args ⊑ args') (hs : s ⊑ s') {t' : List (Step A)} {s₁' : TraceState Mem unit} {env' : Env d}
    (hE' : Func.TTailEnters (Step A) g args' s' t' s₁' env') :
    (∃ r t, (∀ (run : Func d → Env d → List (Operation d) →
        ExceptT Stuck (TraceM (Step A) (TraceState Mem unit)) (Result (List (DVal d) × Nat))) body,
      (Func.tailBody run g args body).run s (.error (r, t))) ∧
      List.IsRefinedPrefix t t') ∨
    ∃ t s₁ env, Func.TTailEnters (Step A) g args s t s₁ env ∧ t ⊑ t' ∧ s₁ ⊑ s₁' ∧
      env.IsRefinedBy env' := by
  obtain ⟨args₁', he', rfl⟩ := hE'
  obtain ⟨e, he, hal⟩ := hm.enterArgs _ ha _ _
    (TraceState.IsRefinedBy.enter (TraceState.IsRefinedBy.exit hs)) _ he'
  rcases e with ⟨r, t⟩ | ⟨args₁, t, s₁⟩
  · exact .inl ⟨r, t, fun run body => Func.tailBody_iff.2 (.inl ⟨r, t, he, rfl⟩), hal⟩
  obtain ⟨hargs₁, ht, hs₁⟩ := hal
  exact .inr ⟨_, _, _, ⟨args₁, he, rfl⟩, ht, hs₁, Env.isRefinedBy_bindParams g hargs₁⟩

end Koan
