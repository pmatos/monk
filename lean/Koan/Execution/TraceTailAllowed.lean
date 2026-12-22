import Koan.Execution.TraceGuardCall
import Koan.Execution.TraceCallSource

/-!
# A tail call of the target, allowed under a trace guard

The tail-call case of `Func.traceOps_tAllowed`
(`Koan.Execution.TraceCallsAllowed`). A tail call (ADR-2026-11-09-1553)
runs its callee in its caller's place, from the traced state with its
caller's frame left and a fresh one entered, and the callee keeps that
frame (#53's stage 3b). The same function in both modules is allowed by
the induction, from the entry that the guard's tail clause pairs, with
traced states compared once the innermost frame is left. A black box
speaks only of whole calls: with the default hooks, a call of the callee
from the traced state with the caller's frame left runs the same ops from
the same entry and leaves the callee's frame. So the black box, at the
entry condition that the guard's tail clause gives with the caller's frame
left, allows the tail call's callee once its frame is left
(`TAllowedExit.tailOfCall`). Other hooks keep this hypothesis, the default
hooks or no black box, until #293 lets a black box speak of tail calls.
-/

namespace Koan

open Memory

variable {A : Type} [HRefinement A A] {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem]
  {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d (TraceM (Step A) (TraceState Mem unit))]
  [DialectExtCall d (TraceM (Step A) (TraceState Mem unit))] [TyRefinement d.Ty]

/-- A way of ending of the traced layer of marked traces. -/
local notation "End" =>
  TraceEnd (Step A) (TraceState Mem unit) (Except Stuck (Result (List (DVal d) × Nat)))

variable {agree : TraceAgree d (TraceState Mem unit)}
  {G : TCfg d Mem unit → TCfg d Mem unit → Prop}
  {atCall : Func d → CallInputRel d (TraceState Mem unit)}

/-- Every return and UB of a tail call of the target is allowed by the
source's run of the same op, when every run of the target at a smaller
budget is (`ih`), from a pair of the guard `G`: the source's rule that picks
the callee hits UB first, or the source tail-calls the same symbol on
arguments that the target's refine, the guard's call, whose callee allows
the target's. -/
theorem Func.traceOps_tAllowed_tail (hm : HooksTraceMonotone (Step A) (TraceState Mem unit) d)
    {M M' : Module d}
    (h293 : HooksDefault d (TraceM (Step A) (TraceState Mem unit)) ∨ ∀ x, M.func? x = M'.func? x)
    (hmono : ∀ g ∈ M.funcs, g.TraceOpsMonotone (Step A) (TraceState Mem unit) agree)
    (hcalls : TraceCallsRefined A Mem unit M M' atCall) (hG : TCfg.Guard A agree M M' G atCall)
    {n : Nat}
    (ih : ∀ m < n + 1, ∀ (f : Func d) (env env' : Env d) (os : List (Operation d))
      (s s' : TraceState Mem unit), f.TraceOpsMonotone (Step A) (TraceState Mem unit) agree →
      TraceMonotoneOps (Step A) (TraceState Mem unit) os agree → env.IsRefinedBy env' → s ⊑ s' →
      G ⟨f, env, os, s⟩ ⟨f, env', os, s'⟩ →
      ∀ e', Func.traceOps (Step A) M' m f env' os s' e' →
        TAllowedExit (HooksDefault d (TraceM (Step A) (TraceState Mem unit))) (fun N => Func.traceOps (Step A) M N f env os s) e')
    {f : Func d} {env env' : Env d} {o : Operation d} {os : List (Operation d)}
    {s s' : TraceState Mem unit}
    (hpm : callee? o.op = some .picked →
      OpTracePickMonotone (B := Step A) (σ := TraceState Mem unit) o.op)
    (henv : env.IsRefinedBy env') (hS : s ⊑ s') (hGc : G ⟨f, env, o :: os, s⟩ ⟨f, env', o :: os, s'⟩)
    {args' : HVector toType (sig o.op)} {sym : Name} {ts : List d.Ty} {cargs' : HVector toType ts}
    {n' : Nat} {t₀' : List (Step A)} {s₁' : TraceState Mem unit} {g' : Func d}
    {body : List (Operation d)} {genv' : Env d} {e : End}
    (hreg : o.ownsCoreRegion = false) (hargs' : env'.operands (sig o.op) o.operands = .ok args')
    (hT : isTerminator o.op = true) (hos : os = [])
    (ht : Func.TTailsAt M' f o args' s' n sym ts cargs' n' t₀' s₁') (hg' : M'.func? sym = some g')
    (hgr' : g'.results = f.results) (hen' : g'.enter cargs'.toDVals = .ok (body, genv'))
    (hx : Func.traceTail (Step A) M' n' g' cargs'.toDVals body s₁' e) (hd : (e.after t₀').Done) :
    TAllowedExit (HooksDefault d (TraceM (Step A) (TraceState Mem unit))) (fun N => Func.traceOps (Step A) M N f env (o :: os) s) (e.after t₀') := by
  obtain ⟨args, hargs, hr⟩ := henv.operands hargs'
  have hok : ∀ x, M.tailCallable (sig o.op).tail f.results f.resultAttrsAll x = true →
      M'.tailCallable (sig o.op).tail f.results f.resultAttrsAll x = true :=
    Module.tailCallable_of_calls hcalls.1 (fun _ _ bb => ⟨bb.params, bb.results, bb.resultAttrs⟩) _ _ _
  rcases ht.source hr hS hok hpm with ⟨cargs, t₀, s₁, hc₀, hcr, ht₀, hs₁⟩ | ⟨hpc, r, t, hpu, htp⟩
  case inr =>
    refine TAllowedExit.of_someUB ⟨1, r, t, (Func.tStepPath_iff (TraceEnd.notStuck_error _ _)).2
      (.tailPickUB (n := 0) hreg hargs hT hos hpc hpu), Step.actsOf_isRefinedPrefix ?_⟩
    rw [TraceEnd.trace_after]
    exact htp.append_right _
  obtain ⟨g, hg⟩ : ∃ g, M.func? sym = some g := by
    rcases hcalls.1 sym with heq | ⟨g, _, hg, _⟩
    · exact ⟨g', heq ▸ hg'⟩
    · exact ⟨g, hg⟩
  obtain ⟨cargs, t₀, s₁, hc₀, hcr, ht₀, hs₁, hsame, hbox⟩ :=
    hG.tail hGc rfl rfl hargs hargs' hreg hT ht hg hg' hen' ⟨cargs, t₀, s₁, hc₀, hcr, ht₀, hs₁⟩
  have hgr : g.results = f.results :=
    (Module.results_of_calls hcalls.1 (fun _ _ bb => bb.results) hg hg').symm.trans hgr'
  have hm : ∃ g₂ p, M.func? sym = some g₂ ∧ g₂.enter cargs.toDVals = .ok p ∧
      TAllowedExit (HooksDefault d (TraceM (Step A) (TraceState Mem unit))) (fun N => Func.traceTail (Step A) M N g₂ cargs.toDVals p.1 s₁) e := by
    by_cases heq : g = g'
    · subst heq
      obtain ⟨genv, hen, -⟩ := Func.enter_isRefinedBy (HVector.toDVals_isRefinedBy hcr) hen'
      have hf := hmono g (List.mem_of_find?_eq_some hg)
      refine ⟨g, (body, genv), hg, hen, ?_⟩
      exact Func.traceTail_tAllowed hm (HVector.toDVals_isRefinedBy hcr) hs₁
        (fun _ u e _ u' e' hE hE' he hu e₀ he₀ => ih _ (Nat.lt_succ_of_le ht.le.1) _ e e' _ u u' hf
          (hf.enter hen') he hu (hsame rfl _ _ _ _ _ _ hE hE' he hu) e₀ he₀) hx
    · have hne : M.func? sym ≠ M'.func? sym := fun h =>
        heq (Option.some.inj (hg.symm.trans (h ▸ hg')))
      have : HooksDefault d (TraceM (Step A) (TraceState Mem unit)) :=
        h293.resolve_right fun h => hne (h sym)
      obtain ⟨g₃, g₄, hg₃, hg₄, bb⟩ := (hcalls.1 sym).resolve_left fun h => hne h.symm
      cases Option.some.inj (hg.symm.trans hg₃)
      cases Option.some.inj (hg'.symm.trans hg₄)
      have hd₀ : TraceEnd.Done (e.map fun p => (p.1, p.2.1,
          ({ p.2.2 with mem := p.2.2.mem.exit } : TraceState Mem unit))) := by
        have := hd.of_after
        rcases e with ⟨_, _⟩ | ⟨_ | (_ | _), _, _⟩ <;> first | trivial | exact this.elim
      obtain ⟨⟨body₂, genv₂⟩, hen, hm⟩ := bb.allowed hcr (TraceState.IsRefinedBy.exit hs₁)
        (hbox heq) hen' ((Func.traceCall_iff_default hen').2
          ⟨e, (Func.traceTail_iff_default hen').1 hx, rfl⟩) hd₀
      exact ⟨g, (body₂, genv₂), hg, hen, TAllowedExit.tailOfCall hen hm⟩
  obtain ⟨g₂, p, hg₂, hen, hm⟩ := hm
  cases Option.some.inj (hg.symm.trans hg₂)
  refine TAllowedExit.of_step (k := 0) (N₀ := n - n') (Step.actsOf_isRefinedBy ht₀)
    (fun N x hdx hx₁ => ?_) hm
  rw [TraceEnd.addLeft_zero, show n - n' + N + 1 = N + (n - n') + 1 by omega]
  exact (Func.tStepPath_iff hdx.notStuck.after).2
    (.tail hreg hargs hT hos (hc₀.at N) hg hgr hen hx₁)

end Koan
