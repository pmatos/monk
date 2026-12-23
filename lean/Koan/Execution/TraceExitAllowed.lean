import Koan.Execution.TraceBlackBox
import Koan.Execution.TraceTailsAt
import Koan.Execution.TraceEnters
import Koan.Execution.EnvRefine

/-!
# Allowed once the innermost frame is left

A tail call's callee keeps its frame, which the call that began the chain
of tail calls leaves (#53's stage 3b, ruled on #260 on 2026-12-09). A
traced black box speaks of whole calls, so of the traced state after a
call's frame is left. A tail call of a black box is then related to the
source only once the callee's frame is left, and so is a traced run of
ops: `TAllowedExit Q` is `TAllowed` with a return's traced states compared
as they are or, when `Q` holds, once the innermost frame is left. The
theorems take `Q` to say that the hooks do the default at the places of
the functions that run, which a tail call of a black box needs (#293); a call that copies a result out of the callee's frame, as an
`sret` result is (#53), needs that frame's units, which a frame, left, no
longer shows. That is what a call needs, since a call leaves its
callee's frame (`Func.traceCall_tAllowed`, which asks that what a call
gives as results be monotone once the frame is left, `HooksLeaveExit`,
which monotone places give), and
what a tail call gives through its entries (`Func.traceTail_tAllowed`) or,
at places that do the default, through a black box
(`TAllowedExit.tailOfCall`).
#293 tracks a black box's statement of a tail run, which would let the
tail theorems drop that hypothesis.
-/

namespace Koan

open Memory

section

variable {A : Type} [HRefinement A A] {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem]
  {V : Type} [HRefinement V V]

/-- The source `src` allows the target's path at some budget, as `TAllowed`
says, with the traced states compared as they are, or, when `Q` holds, once
the innermost frame is left (`TraceState.ExitRefined`). A black box speaks
of traced states only once the frame is left, and only with the default
hooks, which `Q` says (#293). -/
def TAllowedExit (Q : Prop) (src : Nat → Paths (TraceEnd (Step A) (TraceState Mem unit) (Except Stuck (Result (V × Nat))))) :
    TraceEnd (Step A) (TraceState Mem unit) (Except Stuck (Result (V × Nat))) → Prop
  | .ok (.ok (.ret (v', _)), mt', s') => TSomeUB src mt' ∨
      ∃ N v k mt s, src N (.ok (.ok (.ret (v, k)), mt, s)) ∧ v ⊑ v' ∧
        Step.actsOf mt ⊑ Step.actsOf mt' ∧ s.ExitRefined Q s'
  | .error (_, mt') => TSomeUB src mt'
  | _ => True

variable {Q : Prop} {src c : Nat → Paths (TraceEnd (Step A) (TraceState Mem unit) (Except Stuck (Result (V × Nat))))}

/-- UB at some budget after acts that a path first shows allows it. -/
theorem TAllowedExit.of_someUB
    {e' : TraceEnd (Step A) (TraceState Mem unit) (Except Stuck (Result (V × Nat)))}
    (h : TSomeUB src (TraceEnd.trace e')) : TAllowedExit Q src e' := by
  rcases e' with ⟨_, _⟩ | ⟨_ | (_ | _), _, _⟩
  · exact h
  · trivial
  · exact .inl h
  · trivial

/-- A path allowed by the rest of a run is allowed by the whole, as
`TAllowed.of_step` says. -/
theorem TAllowedExit.of_step {k N₀ : Nat} {t t' : List (Step A)}
    (ht : Step.actsOf t ⊑ Step.actsOf t')
    (hstep : ∀ N x, TraceEnd.Done x → c N x → src (N₀ + N + 1) ((x.addLeft k).after t))
    {e' : TraceEnd (Step A) (TraceState Mem unit) (Except Stuck (Result (V × Nat)))} :
    TAllowedExit Q c e' → TAllowedExit Q src (e'.after t') := by
  have ub : ∀ {mt'}, TSomeUB c mt' → TSomeUB src (t' ++ mt') := fun ⟨N, r, mt, h, hle⟩ =>
    ⟨_, r, t ++ mt, hstep N (.error (r, mt)) (by exact trivial) h, by
      rw [Step.actsOf_append, Step.actsOf_append]; exact hle.append_left ht⟩
  rcases e' with ⟨_, _⟩ | ⟨_ | (⟨_, _⟩ | _), _, _⟩
  · exact ub
  · exact fun _ => trivial
  · rintro (h | ⟨N, v, i, mt, s, h, hv, hmt, hs⟩)
    · exact .inl (ub h)
    · refine .inr ⟨_, v, i + k, t ++ mt, s, hstep N _ (by exact trivial) h, hv, ?_, hs⟩
      rw [Step.actsOf_append, Step.actsOf_append]
      exact List.IsRefinedBy.append ht hmt
  · exact fun _ => trivial

/-- A path allowed by the rest of a run, at each budget, after acts that
refine the target's first ones, is allowed by the whole. -/
theorem TAllowedExit.after {t t' : List (Step A)} (ht : Step.actsOf t ⊑ Step.actsOf t')
    (hstep : ∀ N x, TraceEnd.Done x → c N x → src N (x.after t))
    {e' : TraceEnd (Step A) (TraceState Mem unit) (Except Stuck (Result (V × Nat)))} :
    TAllowedExit Q c e' → TAllowedExit Q src (e'.after t') := by
  have ub : ∀ {mt'}, TSomeUB c mt' → TSomeUB src (t' ++ mt') := fun ⟨N, r, mt, h, hle⟩ =>
    ⟨N, r, t ++ mt, hstep N (.error (r, mt)) (by exact trivial) h, by
      rw [Step.actsOf_append, Step.actsOf_append]; exact hle.append_left ht⟩
  rcases e' with ⟨_, _⟩ | ⟨_ | (⟨_, _⟩ | _), _, _⟩
  · exact ub
  · exact fun _ => trivial
  · rintro (h | ⟨N, v, i, mt, s, h, hv, hmt, hs⟩)
    · exact .inl (ub h)
    · refine .inr ⟨N, v, i, t ++ mt, s, hstep N _ (by exact trivial) h, hv, ?_, hs⟩
      rw [Step.actsOf_append, Step.actsOf_append]
      exact List.IsRefinedBy.append ht hmt
  · exact fun _ => trivial

end

variable {A : Type} [HRefinement A A] {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem]
  {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d (TraceM (Step A) (TraceState Mem unit))]
  [DialectExtCall d (TraceM (Step A) (TraceState Mem unit))] [TyRefinement d.Ty]

/-- A path of a call in the target, done, is allowed by the call in the
source, on arguments that the target's refine and from a traced state that
the target's refines, when the places of a call are monotone and each
path of the target's callee's ops is allowed by the source's once the
innermost frame is left, on arguments and from traced states that refine
others, the frames compared only when `Q` makes the callee's places do the
default: the call leaves it. -/
theorem Func.traceCall_tAllowed (hm : HooksTraceMonotone (Step A) (TraceState Mem unit) d)
    {Q : Prop} {M M' : Module d} {n : Nat} {g : Func d}
    (hQ : Q → g.HooksDefaultAt (TraceM (Step A) (TraceState Mem unit))) {args args' : List (DVal d)}
    {body : List (Operation d)} {s s' : TraceState Mem unit} (hargs : args ⊑ args') (hS : s ⊑ s')
    (h : ∀ t u env t' u' env', Func.TEnters (Step A) g args s t u env →
      Func.TEnters (Step A) g args' s' t' u' env' → env.IsRefinedBy env' → u ⊑ u' → ∀ e₀,
      Func.traceOps (Step A) M' n g env' body u' e₀ →
      TAllowedExit Q (fun N => Func.traceOps (Step A) M N g env body u) e₀)
    {e' : TraceEnd (Step A) (TraceState Mem unit) (Except Stuck (Result (List (DVal d) × Nat)))}
    (he' : Func.traceCall (Step A) M' n g args' body s' e') :
    TAllowed (fun N => Func.traceCall (Step A) M N g args body s) e' := by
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
      Func.traceCall (Step A) M N g args body s (.error (r, mt)) → List.IsRefinedPrefix mt mt' →
      TSomeUB (fun N => Func.traceCall (Step A) M N g args body s) mt' :=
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
      TSomeUB (fun N => Func.traceCall (Step A) M N g args body s) (t₁' ++ (t₂' ++ rest)) ∨
      ∃ t₁ s₁ a t₂ s₂, resultSlots (m := TraceM (Step A) (TraceState Mem unit)) g.resultAttrsAll
          g.results s (.ok (slots, t₁, s₁)) ∧
        enterArgs (m := TraceM (Step A) (TraceState Mem unit)) g.paramAttrsAll args
          { s₁ with mem := s₁.mem.enter } (.ok (a, t₂, s₂)) ∧
        t₁ ⊑ t₁' ∧ a ⊑ a' ∧ t₂ ⊑ t₂' ∧ s₂ ⊑ s₂' := by
    intro slots t₁' s₁' a' t₂' s₂' rest hs' he''
    obtain ⟨e₁, hs, hle₁⟩ := hsl _ hs'
    rcases e₁ with ⟨r₁, t₁⟩ | ⟨slots₁, t₁, s₁⟩
    · exact .inl (ub (N := 0) (Func.traceCall_iff.2 (.slotUB hs)) (hle₁.append_right _))
    obtain ⟨rfl, ht₁, hs₁⟩ := hle₁
    obtain ⟨e₂, he, hle₂⟩ := hm.enterArgs g.paramAttrsAll hargs _ _
      (TraceState.IsRefinedBy.enter hs₁) _ he''
    rcases e₂ with ⟨r₂, t₂⟩ | ⟨a, t₂, s₂⟩
    · exact .inl (ub (N := 0) (Func.traceCall_iff.2 (.enterUB hs he))
        (List.IsRefinedPrefix.append_left ht₁ (hle₂.append_right _)))
    obtain ⟨ha, ht₂, hs₂⟩ := hle₂
    exact .inr ⟨t₁, s₁, a, t₂, s₂, hs, he, ht₁, ha, ht₂, hs₂⟩
  cases Func.traceCall_iff.1 he' with
  | slotUB hs' =>
    obtain ⟨e₁, hs, hle₁⟩ := hsl _ hs'
    rcases e₁ with ⟨r₁, t₁⟩ | ⟨_, _, _⟩
    · exact ub (N := 0) (Func.traceCall_iff.2 (.slotUB hs)) hle₁
    · exact hle₁.elim
  | enterUB hs' he'' =>
    obtain ⟨e₁, hs, hle₁⟩ := hsl _ hs'
    rcases e₁ with ⟨r₁, t₁⟩ | ⟨slots₁, t₁, s₁⟩
    · exact ub (N := 0) (Func.traceCall_iff.2 (.slotUB hs)) (hle₁.append_right _)
    obtain ⟨rfl, ht₁, hs₁⟩ := hle₁
    obtain ⟨e₂, he, hle₂⟩ := hm.enterArgs g.paramAttrsAll hargs _ _
      (TraceState.IsRefinedBy.enter hs₁) _ he''
    rcases e₂ with ⟨r₂, t₂⟩ | ⟨_, _, _⟩
    · exact ub (N := 0) (Func.traceCall_iff.2 (.enterUB hs he)) (List.IsRefinedPrefix.append_left ht₁ hle₂)
    · exact hle₂.elim
  | @body slots t₁' s₁' a' t₂' s₂' e₁' hs' he'' hr' hne₁' =>
    rcases e₁' with ⟨r, t₃'⟩ | ⟨y, t₃', s₃'⟩
    · rcases before t₃' hs' he'' with hu | ⟨t₁, s₁, a, t₂, s₂, hs, he, ht₁, ha, ht₂, hs₂⟩
      · exact hu
      obtain ⟨N, r₀, mt, hN, hp⟩ := h hs he hs' he'' ha hs₂ _ hr'
      exact ⟨N, r₀, t₁ ++ (t₂ ++ mt), Func.traceCall_iff.2 (.body hs he hN fun _ _ _ h => nomatch h),
        acts ht₁ (acts ht₂ hp)⟩
    · rcases y with _ | (_ | ⟨_, _⟩) <;> first | trivial | exact absurd rfl (hne₁' _ _ _)
  | @leaveUB slots t₁' s₁' a' t₂' s₂' vs' k t₃' s₃' r t hs' he'' hr' hl' =>
    rcases before (t₃' ++ t) hs' he'' with hu | ⟨t₁, s₁, a, t₂, s₂, hs, he, ht₁, ha, ht₂, hs₂⟩
    · exact hu
    rcases h hs he hs' he'' ha hs₂ _ hr' with ⟨N, r₀, mt, hN, hp⟩ | ⟨N, vs, k₀, mt, s₃, hN, hvs, hmt, hs₃⟩
    · refine ⟨N, r₀, t₁ ++ (t₂ ++ mt), Func.traceCall_iff.2 (.body hs he hN fun _ _ _ h => nomatch h),
        acts ht₁ (acts ht₂ ?_)⟩
      rw [Step.actsOf_append]
      exact hp.append_right _
    obtain ⟨e₄, hl, hle₄⟩ := hl slots hvs _ _ hs₃ _ hl'
    rcases e₄ with ⟨r₄, t₄⟩ | ⟨_, _, _⟩
    · refine ⟨N, r₄, t₁ ++ (t₂ ++ (mt ++ t₄)), Func.traceCall_iff.2 (.leaveUB hs he hN hl),
        acts ht₁ (acts ht₂ ?_)⟩
      rw [Step.actsOf_append, Step.actsOf_append]
      exact (Step.actsOf_isRefinedPrefix hle₄).append_left hmt
    · exact hle₄.elim
  | @ret slots t₁' s₁' a' t₂' s₂' vs' k t₃' s₃' ws' t₄' s₄' hs' he'' hr' hl' =>
    rcases before (t₃' ++ t₄') hs' he'' with hu | ⟨t₁, s₁, a, t₂, s₂, hs, he, ht₁, ha, ht₂, hs₂⟩
    · exact .inl hu
    rcases h hs he hs' he'' ha hs₂ _ hr' with ⟨N, r₀, mt, hN, hp⟩ | ⟨N, vs, k₀, mt, s₃, hN, hvs, hmt, hs₃⟩
    · refine .inl ⟨N, r₀, t₁ ++ (t₂ ++ mt),
        Func.traceCall_iff.2 (.body hs he hN fun _ _ _ h => nomatch h), acts ht₁ (acts ht₂ ?_)⟩
      rw [Step.actsOf_append]
      exact hp.append_right _
    obtain ⟨e₄, hl, hle₄⟩ := hl slots hvs _ _ hs₃ _ hl'
    rcases e₄ with ⟨r₄, t₄⟩ | ⟨ws, t₄, s₄⟩
    · refine .inl ⟨N, r₄, t₁ ++ (t₂ ++ (mt ++ t₄)), Func.traceCall_iff.2 (.leaveUB hs he hN hl),
        acts ht₁ (acts ht₂ ?_)⟩
      rw [Step.actsOf_append, Step.actsOf_append]
      exact (Step.actsOf_isRefinedPrefix hle₄).append_left hmt
    obtain ⟨hws, ht₄, hs₄⟩ := hle₄
    refine .inr ⟨N, ws, k₀, t₁ ++ (t₂ ++ (mt ++ t₄)), _, Func.traceCall_iff.2 (.ret hs he hN hl),
      hws, ?_, hs₄⟩
    simp only [Step.actsOf_append]
    exact List.IsRefinedBy.append (Step.actsOf_isRefinedBy ht₁) (List.IsRefinedBy.append
      (Step.actsOf_isRefinedBy ht₂) (List.IsRefinedBy.append hmt (Step.actsOf_isRefinedBy ht₄)))

/-- Each return and UB of a tail call in the target is allowed by the
source's, once the innermost frame is left, on arguments that the target's
refine and from a traced state that the target's refines, when a call's
places are monotone in the traced layer, and the callee's ops from each
entry of the source's allow those of each of the target's entries that it
refines. -/
theorem Func.traceTail_tAllowed (hm : HooksTraceMonotone (Step A) (TraceState Mem unit) d)
    {Q : Prop} {M M' : Module d} {n : Nat} {g : Func d} {args args' : List (DVal d)}
    {body : List (Operation d)} {s s' : TraceState Mem unit} (hargs : args ⊑ args') (hS : s ⊑ s')
    (h : ∀ t u env t' u' env', Func.TTailEnters (Step A) g args s t u env →
      Func.TTailEnters (Step A) g args' s' t' u' env' → env.IsRefinedBy env' → u ⊑ u' → ∀ e₀,
      Func.traceOps (Step A) M' n g env' body u' e₀ →
      TAllowedExit Q (fun N => Func.traceOps (Step A) M N g env body u) e₀)
    {e' : TraceEnd (Step A) (TraceState Mem unit) (Except Stuck (Result (List (DVal d) × Nat)))}
    (he' : Func.traceTail (Step A) M' n g args' body s' e') :
    TAllowedExit Q (fun N => Func.traceTail (Step A) M N g args body s) e' := by
  have hs₀ := TraceState.IsRefinedBy.enter (TraceState.IsRefinedBy.exit hS)
  rcases Func.traceTail_iff.1 he' with ⟨r, t, hu', rfl⟩ | ⟨a', t₁', s₁', e₁', hen', hr', rfl⟩
  · obtain ⟨e₁, he, hle⟩ := hm.enterArgs g.paramAttrsAll hargs _ _ hs₀ _ hu'
    rcases e₁ with ⟨r₁, t₁⟩ | ⟨_, _, _⟩
    · exact ⟨0, r₁, t₁, Func.traceTail_iff.2 (.inl ⟨r₁, t₁, he, rfl⟩), Step.actsOf_isRefinedPrefix hle⟩
    · exact hle.elim
  · obtain ⟨e₁, he, hle⟩ := hm.enterArgs g.paramAttrsAll hargs _ _ hs₀ _ hen'
    rcases e₁ with ⟨r₁, t₁⟩ | ⟨a, t₁, s₁⟩
    · refine TAllowedExit.of_someUB ⟨0, r₁, t₁, Func.traceTail_iff.2 (.inl ⟨r₁, t₁, he, rfl⟩), ?_⟩
      rw [TraceEnd.trace_after]
      exact Step.actsOf_isRefinedPrefix (hle.append_right _)
    obtain ⟨ha, ht₁, hs₁⟩ := hle
    exact TAllowedExit.after (Step.actsOf_isRefinedBy ht₁)
      (fun N x _ hx => Func.traceTail_iff.2 (.inr ⟨a, t₁, s₁, x, he, hx, rfl⟩))
      (h t₁ s₁ (g.bindParams a) t₁' s₁' (g.bindParams a') ⟨a, he, rfl⟩ ⟨a', hen', rfl⟩
        (Env.isRefinedBy_bindParams g ha) hs₁ _ hr')

omit [HRefinement A A] [TyRefinement d.Ty] in
/-- Each path of a call from the traced state with the caller's frame left
is a path of a tail call's callee in its caller's place, its frame then
left: with the default hooks at the callee's places, both run the callee's
ops from the same traced state. -/
theorem Func.traceTail_of_call
    {M : Module d} {n : Nat} {g : Func d} (hg : g.HooksDefaultAt (TraceM (Step A) (TraceState Mem unit)))
    {args : List (DVal d)} {genv : Env d}
    {body : List (Operation d)} (hen : g.enter args = .ok (body, genv)) {s : TraceState Mem unit}
    {e₀ : TraceEnd (Step A) (TraceState Mem unit) (Except Stuck (Result (List (DVal d) × Nat)))}
    (h : Func.traceCall (Step A) M n g args body { s with mem := s.mem.exit } e₀) :
    ∃ e, Func.traceTail (Step A) M n g args body s e ∧
      e₀ = e.map fun p => (p.1, p.2.1, ({ p.2.2 with mem := p.2.2.mem.exit } : TraceState Mem unit)) := by
  obtain ⟨e, he, rfl⟩ := (Func.traceCall_iff_default hg hen).1 h
  exact ⟨e, (Func.traceTail_iff_default hg hen).2 he, rfl⟩

/-- A path of a tail call's callee, whose callee's frame then left is a
path that a call of it from the traced state with the caller's frame left
allows, is allowed by the callee in its caller's place once that frame is
left, when `Q` holds: with the default hooks at the callee's places, the
call runs the callee's ops from the traced state the tail call starts its
callee in, and leaves its frame. -/
theorem TAllowedExit.tailOfCall {Q : Prop} (hQ : Q)
    {M : Module d} {g : Func d} (hg : g.HooksDefaultAt (TraceM (Step A) (TraceState Mem unit)))
    {args : List (DVal d)} {genv : Env d}
    {body : List (Operation d)} (hen : g.enter args = .ok (body, genv)) {s : TraceState Mem unit}
    {e : TraceEnd (Step A) (TraceState Mem unit) (Except Stuck (Result (List (DVal d) × Nat)))}
    (h : TAllowed (fun N => Func.traceCall (Step A) M N g args body { s with mem := s.mem.exit })
      (e.map fun p => (p.1, p.2.1, ({ p.2.2 with mem := p.2.2.mem.exit } : TraceState Mem unit)))) :
    TAllowedExit Q (fun N => Func.traceTail (Step A) M N g args body s) e := by
  have ub : ∀ {mt'}, TSomeUB (fun N => Func.traceCall (Step A) M N g args body
      { s with mem := s.mem.exit }) mt' →
      TSomeUB (fun N => Func.traceTail (Step A) M N g args body s) mt' := by
    rintro _ ⟨N, r, mt, hN, hle⟩
    obtain ⟨e₁, h₁, he₁⟩ := Func.traceTail_of_call hg hen hN
    rcases e₁ with ⟨r₁, mt₁⟩ | ⟨_, _, _⟩
    · cases he₁
      exact ⟨N, _, _, h₁, hle⟩
    · cases he₁
  rcases e with ⟨_, _⟩ | ⟨_ | (⟨_, _⟩ | _), _, _⟩
  · exact ub h
  · trivial
  · rcases h with hu | ⟨N, v, k, mt, s₂, hN, hv, hmt, hs⟩
    · exact .inl (ub hu)
    obtain ⟨e₁, h₁, he₁⟩ := Func.traceTail_of_call hg hen hN
    rcases e₁ with ⟨_, _⟩ | ⟨x, mt₁, s₁⟩
    · cases he₁
    · cases he₁
      exact .inr ⟨N, _, _, _, s₁, h₁, hv, hmt, .inr ⟨hQ, hs⟩⟩
  · trivial

end Koan
