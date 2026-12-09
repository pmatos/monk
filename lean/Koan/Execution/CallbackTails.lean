import Koan.Execution.CallbackInstructions
import Koan.Execution.TraceCallPath

/-!
# A tail call in the caller's place

A tail call runs its callee from the state with the caller's frame left
and a fresh one entered, and each path that does not hit UB leaves the
callee's frame and enters an empty one (ADR-2026-11-09-1553). That is the
callee's dispatch from the state with the caller's frame left, followed by
entering an empty frame. A guarded tail call therefore needs only a local
contract on that dispatch, as a call does.
-/

namespace Koan.CallInteraction

open Memory

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  {A N : Type} [DecidableEq N] {w : N → Nat} [DialectDenote d (TraceM (Step A) (TraceState N w))]
  (respond : Respond d (TraceM (Step A) (TraceState N w)))

/-- Entering an empty frame on every path's final state. -/
abbrev enterEnd (e : CompletedEnd d (Step A) (TraceState N w)) : CompletedEnd d (Step A) (TraceState N w) :=
  e.map fun p => (p.1, p.2.1, { p.2.2 with mem := p.2.2.mem.enter })

omit [DecidableEq d.Ty] [DialectSignature d] [DialectCall d] [DecidableEq N]
  [DialectDenote d (TraceM (Step A) (TraceState N w))] in
theorem enterEnd_notStuck {e : CompletedEnd d (Step A) (TraceState N w)} (h : (enterEnd e).NotStuck) :
    e.NotStuck := by
  rcases e with ⟨_, _⟩ | ⟨_ | _, _, _⟩
  · exact TraceEnd.notStuck_error _ _
  · exact (h _ _ _ rfl).elim
  · exact TraceEnd.notStuck_ok _ _ _

/-- A tail call's callee in its caller's place ends as the callee's
dispatch from the state with the caller's frame left, then an empty frame. -/
theorem tail_iff_enter [HooksDefault d (TraceM (Step A) (TraceState N w))] {M : Module d} {k : Nat} {g : Func d} {vs : List (DVal d)}
    {body : List (Operation d)} {genv : Env d} (entered : g.enter vs = .ok (body, genv))
    {s : TraceState N w} {e : CompletedEnd d (Step A) (TraceState N w)} (h : e.NotStuck) :
    (inTail (program respond M k g genv body)).run s e ↔
      ∃ e₀, (enter respond M k g vs).run { s with mem := s.mem.exit } e₀ ∧ e = enterEnd e₀ := by
  constructor
  · intro path
    obtain ⟨e₁, h₁, rfl⟩ := (TraceM.run_inTail _ _ _).1 path
    have ne : TraceEnd.NotStuck (e₁.map fun r => (r.1, r.2.1,
        ({ r.2.2 with mem := r.2.2.mem.exit } : TraceState N w))) := by
      rcases e₁ with ⟨_, _⟩ | ⟨_ | _, _, _⟩
      · exact TraceEnd.notStuck_error _ _
      · exact (h _ _ _ rfl).elim
      · exact TraceEnd.notStuck_ok _ _ _
    refine ⟨_, (Func.callWith_traceRun ne).2 ⟨_, entered, (Func.callBody_traceRun_default entered).2 ⟨e₁, h₁, rfl⟩⟩, ?_⟩
    rcases e₁ with ⟨_, _⟩ | ⟨_, _, _⟩ <;> rfl
  · rintro ⟨e₀, h₀, rfl⟩
    obtain ⟨⟨body', genv'⟩, hen, h₀⟩ := (Func.callWith_traceRun (enterEnd_notStuck h)).1 h₀
    rw [entered] at hen
    cases hen
    obtain ⟨e₁, h₁, rfl⟩ := (Func.callBody_traceRun_default entered).1 h₀
    refine (TraceM.run_inTail _ _ _).2 ⟨e₁, h₁, ?_⟩
    rcases e₁ with ⟨_, _⟩ | ⟨_, _, _⟩ <;> rfl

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

/-- A source tail call allows each target path that its callee's dispatch
allows, from the state with the caller's frame left, after acts that refine
the target's. -/
theorem tail_allowed [HooksDefault d (TraceM (Step A) (TraceState N w))]
    {M : Module d} {n k : Nat} {f g : Func d} {env : Env d} {o : Operation d}
    {os : List (Operation d)} {args : HVector toType (sig o.op)} {sym : Name} {ts : List d.Ty}
    {vs : HVector toType ts} {u u' : List (Step A)} {s before : TraceState N w}
    (region : o.ownsCoreRegion = false) (operands : env.operands (sig o.op) o.operands = .ok args)
    (term : isTerminator o.op = true) (empty : os = [])
    (sel : Func.TTailsAt M f o args s n sym ts vs k u before) (found : M.func? sym = some g)
    (results : g.results = f.results) (refines : Step.actsOf u ⊑ Step.actsOf u')
    {e₀ : CompletedEnd d (Step A) (TraceState N w)}
    (allowed : TAllowed (fun m => (enter respond M m g vs.toDVals).run { before with mem := before.mem.exit }) e₀) :
    TAllowed (fun m => (program respond M m f env (o :: os)).run s) ((enterEnd e₀).after u') := by
  let c := fun m (x : CompletedEnd d (Step A) (TraceState N w)) =>
    ∃ x₀, (enter respond M m g vs.toDVals).run { before with mem := before.mem.exit } x₀ ∧ x = enterEnd x₀
  refine Koan.TAllowed.of_step (N₀ := n - k) (k := 0) (c := c) refines (fun m x done hx => ?_) ?_
  · obtain ⟨x₀, h₀, rfl⟩ := hx
    obtain ⟨body, genv, hen⟩ := enter_ok respond (enterEnd_notStuck done.notStuck) h₀
    have ht := (tail_iff_enter respond hen done.notStuck).2 ⟨x₀, h₀, rfl⟩
    rw [TraceEnd.addLeft_zero, show n - k + m + 1 = m + (n - k) + 1 by omega]
    exact (head_iff respond done.notStuck.after).2 (.tail region operands term empty (sel.at m) found results hen ht)
  · have ub : ∀ {mt'}, TSomeUB (fun m => (enter respond M m g vs.toDVals).run
        { before with mem := before.mem.exit }) mt' → TSomeUB c mt' :=
      by rintro mt' ⟨m, r, mt, h, pre⟩; exact ⟨m, r, mt, ⟨_, h, rfl⟩, pre⟩
    rcases e₀ with ⟨_, _⟩ | ⟨_ | (⟨_, _⟩ | _), _, _⟩
    · exact ub allowed
    · trivial
    · rcases allowed with early | ⟨m, v, i, mt, s₁, h, hv, hmt, hs⟩
      · exact .inl (ub early)
      · exact .inr ⟨m, v, i, mt, _, ⟨_, h, rfl⟩, hv, hmt, TraceState.IsRefinedBy.enter hs⟩
    · trivial

end Koan.CallInteraction
