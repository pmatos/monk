import Koan.Execution.TraceBlackBox
import Koan.Execution.TraceTailsAt

/-!
# Allowed once the innermost frame is left

A tail call's callee keeps its frame, which the call that began the chain
of tail calls leaves (#53's stage 3b, ruled on #260 on 2026-12-09). A
traced black box speaks of whole calls, so of the traced state after a
call's frame is left. A tail call of a black box is then related to the
source only once the callee's frame is left, and so, with the default
hooks, is a traced run of ops: `TAllowedExit` is `TAllowed` with the traced
states compared once the innermost frame is left. That is what a call
needs, since a call leaves its callee's frame (`Func.traceCall_tAllowed`),
and what a tail call of a black box gives (`TAllowedExit.tailOfCall`).
#293 tracks a black box's statement of a tail run, which would let the
tail theorems drop the default hooks.
-/

namespace Koan

open Memory

section

variable {A : Type} [HRefinement A A] {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem]
  {V : Type} [HRefinement V V]

/-- The source `src` allows the target's path at some budget, as `TAllowed`
says, with the traced states compared once the innermost frame is left. -/
def TAllowedExit (src : Nat → Paths (TraceEnd (Step A) (TraceState Mem unit) (Except Stuck (Result (V × Nat))))) :
    TraceEnd (Step A) (TraceState Mem unit) (Except Stuck (Result (V × Nat))) → Prop
  | .ok (.ok (.ret (v', _)), mt', s') => TSomeUB src mt' ∨
      ∃ N v k mt s, src N (.ok (.ok (.ret (v, k)), mt, s)) ∧ v ⊑ v' ∧
        Step.actsOf mt ⊑ Step.actsOf mt' ∧
        ({ s with mem := s.mem.exit } : TraceState Mem unit) ⊑ { s' with mem := s'.mem.exit }
  | .error (_, mt') => TSomeUB src mt'
  | _ => True

variable {src c : Nat → Paths (TraceEnd (Step A) (TraceState Mem unit) (Except Stuck (Result (V × Nat))))}

/-- UB at some budget after acts that a path first shows allows it. -/
theorem TAllowedExit.of_someUB
    {e' : TraceEnd (Step A) (TraceState Mem unit) (Except Stuck (Result (V × Nat)))}
    (h : TSomeUB src (TraceEnd.trace e')) : TAllowedExit src e' := by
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
    TAllowedExit c e' → TAllowedExit src (e'.after t') := by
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

end

variable {A : Type} [HRefinement A A] {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem]
  {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d (TraceM (Step A) (TraceState Mem unit))]
  [DialectExtCall d (TraceM (Step A) (TraceState Mem unit))] [TyRefinement d.Ty]

/-- A path of a callee in the target's frame, done, is allowed by the
source's callee in its frame, from traced states of which the target's
refines the source's, when the hooks are the defaults and each path of the
target's callee's ops from the traced state with a frame entered is allowed
by the source's once the innermost frame is left: the call leaves it. -/
theorem Func.traceCall_tAllowed [HooksDefault d (TraceM (Step A) (TraceState Mem unit))]
    {M M' : Module d} {n : Nat} {g g' : Func d} {args args' : List (DVal d)} {genv genv' : Env d}
    {body body' : List (Operation d)} {s s' : TraceState Mem unit}
    (hen : g.enter args = .ok (body, genv)) (hen' : g'.enter args' = .ok (body', genv'))
    (h : ∀ e₀, Func.traceOps (Step A) M' n g' genv' body' { s' with mem := s'.mem.enter } e₀ →
      TAllowedExit (fun N => Func.traceOps (Step A) M N g genv body { s with mem := s.mem.enter })
        e₀)
    {e' : TraceEnd (Step A) (TraceState Mem unit) (Except Stuck (Result (List (DVal d) × Nat)))}
    (he' : Func.traceCall (Step A) M' n g' args' body' s' e') :
    TAllowed (fun N => Func.traceCall (Step A) M N g args body s) e' := by
  have ub : ∀ {mt'}, TSomeUB (fun N => Func.traceOps (Step A) M N g genv body
      { s with mem := s.mem.enter }) mt' →
      TSomeUB (fun N => Func.traceCall (Step A) M N g args body s) mt' :=
    fun ⟨N, r, mt, hN, hle⟩ => ⟨N, r, mt, (Func.traceCall_iff_default hen).2 ⟨_, hN, rfl⟩, hle⟩
  obtain ⟨e₀, h₀, rfl⟩ := (Func.traceCall_iff_default hen').1 he'
  have ha := h e₀ h₀
  rcases e₀ with ⟨_, _⟩ | ⟨_ | (⟨_, _⟩ | _), _, _⟩
  · exact ub ha
  · trivial
  · rcases ha with hu | ⟨N, v, k, mt, s₁, hN, hv, hmt, hs⟩
    · exact .inl (ub hu)
    · exact .inr ⟨N, v, k, mt, _, (Func.traceCall_iff_default hen).2 ⟨_, hN, rfl⟩, hv, hmt, hs⟩
  · trivial

omit [HRefinement A A] [TyRefinement d.Ty] in
/-- Each path of a call from the traced state with the caller's frame left
is a path of a tail call's callee in its caller's place, its frame then
left: with the default hooks, both run the callee's ops from the same
traced state. -/
theorem Func.traceTail_of_call [HooksDefault d (TraceM (Step A) (TraceState Mem unit))]
    {M : Module d} {n : Nat} {g : Func d} {args : List (DVal d)} {genv : Env d}
    {body : List (Operation d)} (hen : g.enter args = .ok (body, genv)) {s : TraceState Mem unit}
    {e₀ : TraceEnd (Step A) (TraceState Mem unit) (Except Stuck (Result (List (DVal d) × Nat)))}
    (h : Func.traceCall (Step A) M n g args body { s with mem := s.mem.exit } e₀) :
    ∃ e, Func.traceTail (Step A) M n g args body s e ∧
      e₀ = e.map fun p => (p.1, p.2.1, ({ p.2.2 with mem := p.2.2.mem.exit } : TraceState Mem unit)) := by
  obtain ⟨e, he, rfl⟩ := (Func.traceCall_iff_default hen).1 h
  exact ⟨e, (Func.traceTail_iff_default hen).2 he, rfl⟩

/-- A path of a tail call's callee, whose callee's frame then left is a
path that a call of it from the traced state with the caller's frame left
allows, is allowed by the callee in its caller's place once that frame is
left: with the default hooks, the call runs the callee's ops from the
traced state the tail call starts its callee in, and leaves its frame. -/
theorem TAllowedExit.tailOfCall [HooksDefault d (TraceM (Step A) (TraceState Mem unit))]
    {M : Module d} {g : Func d} {args : List (DVal d)} {genv : Env d}
    {body : List (Operation d)} (hen : g.enter args = .ok (body, genv)) {s : TraceState Mem unit}
    {e : TraceEnd (Step A) (TraceState Mem unit) (Except Stuck (Result (List (DVal d) × Nat)))}
    (h : TAllowed (fun N => Func.traceCall (Step A) M N g args body { s with mem := s.mem.exit })
      (e.map fun p => (p.1, p.2.1, ({ p.2.2 with mem := p.2.2.mem.exit } : TraceState Mem unit)))) :
    TAllowedExit (fun N => Func.traceTail (Step A) M N g args body s) e := by
  have ub : ∀ {mt'}, TSomeUB (fun N => Func.traceCall (Step A) M N g args body
      { s with mem := s.mem.exit }) mt' →
      TSomeUB (fun N => Func.traceTail (Step A) M N g args body s) mt' := by
    rintro _ ⟨N, r, mt, hN, hle⟩
    obtain ⟨e₁, h₁, he₁⟩ := Func.traceTail_of_call hen hN
    rcases e₁ with ⟨r₁, mt₁⟩ | ⟨_, _, _⟩
    · cases he₁
      exact ⟨N, _, _, h₁, hle⟩
    · cases he₁
  rcases e with ⟨_, _⟩ | ⟨_ | (⟨_, _⟩ | _), _, _⟩
  · exact ub h
  · trivial
  · rcases h with hu | ⟨N, v, k, mt, s₂, hN, hv, hmt, hs⟩
    · exact .inl (ub hu)
    obtain ⟨e₁, h₁, he₁⟩ := Func.traceTail_of_call hen hN
    rcases e₁ with ⟨_, _⟩ | ⟨x, mt₁, s₁⟩
    · cases he₁
    · cases he₁
      exact .inr ⟨N, _, _, _, s₁, h₁, hv, hmt, hs⟩
  · trivial

end Koan
