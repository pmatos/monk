import Koan.Execution.CallbackInstructions
import Koan.Execution.TraceCallPath
import Koan.Execution.TraceExitAllowed

/-!
# A tail call in the caller's place

A tail call runs its callee from the state with the caller's frame left
and a fresh one entered, gives it its arguments there through their
places, and the callee keeps that frame: the call that
began the chain of tail calls leaves it (ADR-2026-11-09-1553; #53's stage
3b, ruled on #260 on 2026-12-09). With the default hooks, leaving the
callee's frame on each path gives a path of the callee's dispatch from the
state with the caller's frame left. A guarded tail call therefore needs
only a local contract on that dispatch, as a call does, and the caller is
then allowed with traced states compared once the innermost frame is left
(`TAllowedExit`).
-/

namespace Koan.CallInteraction

open Memory

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  {A N : Type} [DecidableEq N] {w : N → Nat} [DialectDenote d (TraceM (Step A) (TraceState N w))]
  (respond : Respond d (TraceM (Step A) (TraceState N w)))

/-- Leaving the innermost frame on every path's final state. -/
abbrev exitEnd (e : CompletedEnd d (Step A) (TraceState N w)) : CompletedEnd d (Step A) (TraceState N w) :=
  e.map fun p => (p.1, p.2.1, { p.2.2 with mem := p.2.2.mem.exit })

/-- A tail call's callee in its caller's place, its frame then left, is a
path of the callee's dispatch from the state with the caller's frame
left. -/
theorem tail_enter [HooksDefault d (TraceM (Step A) (TraceState N w))] {M : Module d} {k : Nat}
    {g : Func d} {vs : List (DVal d)} {body : List (Operation d)} {genv : Env d}
    (entered : g.enter vs = .ok (body, genv)) {s : TraceState N w}
    {e : CompletedEnd d (Step A) (TraceState N w)} (h : e.NotStuck)
    (path : (Func.tailBody (program respond M k) g vs body).run s e) :
    (enter respond M k g vs).run { s with mem := s.mem.exit } (exitEnd e) := by
  have ne : (exitEnd e).NotStuck := by
    rcases e with ⟨_, _⟩ | ⟨_ | _, _, _⟩
    · exact TraceEnd.notStuck_error _ _
    · exact (h _ _ _ rfl).elim
    · exact TraceEnd.notStuck_ok _ _ _
  exact (Func.callWith_traceRun ne).2 ⟨_, entered,
    (Func.callBody_traceRun_default entered).2 ⟨e, (Func.tailBody_traceRun_default entered).1 path,
      rfl⟩⟩

/-- A dispatch that does not get stuck enters its function. -/
theorem enter_ok {M : Module d} {k : Nat} {g : Func d} {vs : List (DVal d)} {s : TraceState N w}
    {e : CompletedEnd d (Step A) (TraceState N w)} (h : e.NotStuck) (path : (enter respond M k g vs).run s e) :
    ∃ body genv, g.enter vs = .ok (body, genv) := by
  obtain ⟨⟨body, genv⟩, hen, -⟩ := (Func.callWith_traceRun h).1 path
  exact ⟨body, genv, hen⟩

variable [HRefinement A A] [TyRefinement d.Ty]

/-- A source tail call that matches the one the target selects: the same symbol on
arguments that the target's refine, after acts and from a state that the
target's refine. -/
def TailSelected {o : Operation d} {ts : List d.Ty} (M : Module d) (f : Func d) (args : HVector toType (sig o.op))
    (s : TraceState N w) (n k : Nat) (sym : Name) (vals vals' : HVector toType ts) (u u' : List (Step A))
    (before before' : TraceState N w) : Prop :=
  Func.TTailsAt M f o args s n sym ts vals k u before ∧ vals.Forall₂ TyRefinement.IsRefinedBy vals' ∧
    u ⊑ u' ∧ before ⊑ before'

/-- The selected tail call's local contract: the source tail-calls a
function with its caller's result types, whose dispatch from the state with
the caller's frame left allows the target's. -/
def TailSite (src tgt : Module d) (n : Nat) (f : Func d) (env env' : Env d) (o : Operation d)
    (s s' : TraceState N w) : Prop :=
  ∀ (args args' : HVector toType (sig o.op)), env.operands (sig o.op) o.operands = .ok args →
    env'.operands (sig o.op) o.operands = .ok args' → o.ownsCoreRegion = false → isTerminator o.op = true →
    ∀ k sym ts (vs' : HVector toType ts) (u' : List (Step A)) before',
    Func.TTailsAt tgt f o args' s' n sym ts vs' k u' before' →
    ∀ g', tgt.func? sym = some g' → g'.results = f.results →
    (∃ vs u before, TailSelected src f args s n k sym vs vs' u u' before before') →
    ∃ vs u before g, TailSelected src f args s n k sym vs vs' u u' before before' ∧
      src.func? sym = some g ∧ g.results = f.results ∧
      ∀ out, (enter respond tgt k g' vs'.toDVals).run { before' with mem := before'.mem.exit } out →
        TAllowed (fun m => (enter respond src m g vs.toDVals).run { before with mem := before.mem.exit }) out

/-- A source tail call allows each target path whose callee's frame, left,
its callee's dispatch allows, from the state with the caller's frame left,
after acts that refine the target's, once the innermost frame is left. -/
theorem tail_allowed [HooksDefault d (TraceM (Step A) (TraceState N w))]
    {M : Module d} {n k : Nat} {f g : Func d} {env : Env d} {o : Operation d}
    {os : List (Operation d)} {args : HVector toType (sig o.op)} {sym : Name} {ts : List d.Ty}
    {vs : HVector toType ts} {u u' : List (Step A)} {s before : TraceState N w}
    (region : o.ownsCoreRegion = false) (operands : env.operands (sig o.op) o.operands = .ok args)
    (term : isTerminator o.op = true) (empty : os = [])
    (sel : Func.TTailsAt M f o args s n sym ts vs k u before) (found : M.func? sym = some g)
    (results : g.results = f.results) (refines : Step.actsOf u ⊑ Step.actsOf u')
    {e : CompletedEnd d (Step A) (TraceState N w)}
    (allowed : TAllowed (fun m => (enter respond M m g vs.toDVals).run { before with mem := before.mem.exit })
      (exitEnd e)) :
    TAllowedExit (fun m => (program respond M m f env (o :: os)).run s) (e.after u') := by
  let c := fun m (x : CompletedEnd d (Step A) (TraceState N w)) => ∃ body genv,
    g.enter vs.toDVals = .ok (body, genv) ∧
      (Func.tailBody (program respond M m) g vs.toDVals body).run before x
  refine Koan.TAllowedExit.of_step (N₀ := n - k) (k := 0) (c := c) refines (fun m x done hx => ?_) ?_
  · obtain ⟨body, genv, hen, ht⟩ := hx
    rw [TraceEnd.addLeft_zero, show n - k + m + 1 = m + (n - k) + 1 by omega]
    exact (head_iff respond done.notStuck.after).2 (.tail region operands term empty (sel.at m) found results hen ht)
  · have source : ∀ {m x₀}, (enter respond M m g vs.toDVals).run { before with mem := before.mem.exit } x₀ →
        x₀.NotStuck → ∃ x, c m x ∧ x₀ = exitEnd x := by
      intro m x₀ h ne
      obtain ⟨⟨body, genv⟩, hen, h₁⟩ := (Func.callWith_traceRun ne).1 h
      obtain ⟨x, hx, rfl⟩ := (Func.callBody_traceRun_default hen).1 h₁
      exact ⟨x, ⟨body, genv, hen, (Func.tailBody_traceRun_default hen).2 hx⟩, rfl⟩
    have ub : ∀ {mt'}, TSomeUB (fun m => (enter respond M m g vs.toDVals).run
        { before with mem := before.mem.exit }) mt' → TSomeUB c mt' := by
      rintro mt' ⟨m, r, mt, h, pre⟩
      obtain ⟨x, hx, hxe⟩ := source h (TraceEnd.notStuck_error _ _)
      rcases x with ⟨_, _⟩ | ⟨_, _, _⟩
      · cases hxe
        exact ⟨m, _, _, hx, pre⟩
      · cases hxe
    rcases e with ⟨_, _⟩ | ⟨_ | (⟨_, _⟩ | _), _, _⟩
    · exact ub allowed
    · trivial
    · rcases allowed with early | ⟨m, v, i, mt, s₁, h, hv, hmt, hs⟩
      · exact .inl (ub early)
      obtain ⟨x, hx, hxe⟩ := source h (TraceEnd.notStuck_ok _ _ _)
      rcases x with ⟨_, _⟩ | ⟨_, _, s₂⟩
      · cases hxe
      · cases hxe
        exact .inr ⟨m, _, _, _, s₂, hx, hv, hmt, hs⟩
    · trivial

end Koan.CallInteraction
