import Koan.Execution.TraceGuardCall
import Koan.Execution.TraceCallSource

/-!
# A tail call of the target, allowed under a trace guard

The tail-call case of `Func.traceOps_tAllowed`
(`Koan.Execution.TraceCallsAllowed`). A tail call (ADR-2026-11-09-1553)
runs its callee in its caller's place: from the traced state with its
caller's frame left and a fresh one entered, each path leaving the callee's
frame and entering an empty one. That is a call from the traced state with
the caller's frame left, each path then entering an empty frame
(`Func.traceTail_iff_call`), so a tail call's callee is allowed as a call's
is (`TraceCallsRefined.callee_allowed`): the same function, by the
induction, from the entry that the guard pairs, or a black box, at the
entry condition that the guard's tail clause gives with the caller's frame
left (`TCfg.Guard.tailCall`). Entering an empty frame keeps refinement
(`TAllowed.tailOfCall`).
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

omit [HRefinement A A] [TyRefinement d.Ty] in
/-- A tail call's callee, in its caller's place, ends as a call of it from
the traced state with the caller's frame left, an empty frame then entered. -/
theorem Func.traceTail_iff_call [HooksDefault d (TraceM (Step A) (TraceState Mem unit))]
    {M : Module d} {n : Nat} {g : Func d} {args : List (DVal d)} {genv : Env d}
    {body : List (Operation d)} (hen : g.enter args = .ok (body, genv)) {s : TraceState Mem unit}
    {e : End} :
    Func.traceTail (Step A) M n g genv body s e ↔
      ∃ e₀, Func.traceCall (Step A) M n g args body { s with mem := s.mem.exit } e₀ ∧
        e = e₀.map fun p => (p.1, p.2.1, { p.2.2 with mem := p.2.2.mem.enter }) := by
  constructor
  · intro h
    obtain ⟨e₁, h₁, rfl⟩ := (TraceM.run_inTail _ _ _).1 h
    refine ⟨_, (Func.traceCall_iff_default hen).2 ⟨e₁, h₁, rfl⟩, ?_⟩
    rcases e₁ with ⟨_, _⟩ | ⟨_, _, _⟩ <;> rfl
  · rintro ⟨e₀, h₀, rfl⟩
    obtain ⟨e₁, h₁, rfl⟩ := (Func.traceCall_iff_default hen).1 h₀
    refine (TraceM.run_inTail _ _ _).2 ⟨e₁, h₁, ?_⟩
    rcases e₁ with ⟨_, _⟩ | ⟨_, _, _⟩ <;> rfl

/-- A path allowed by a call of a callee from the traced state with its
caller's frame left, an empty frame then entered, is allowed by the callee
in its caller's place: entering a frame keeps refinement. -/
theorem TAllowed.tailOfCall [HooksDefault d (TraceM (Step A) (TraceState Mem unit))]
    {M : Module d} {g : Func d} {args : List (DVal d)} {genv : Env d} {body : List (Operation d)}
    (hen : g.enter args = .ok (body, genv)) {s : TraceState Mem unit} {e₀ : End}
    (h : TAllowed (fun N => Func.traceCall (Step A) M N g args body { s with mem := s.mem.exit })
      e₀) :
    TAllowed (fun N => Func.traceTail (Step A) M N g genv body s)
      (e₀.map fun p => (p.1, p.2.1, { p.2.2 with mem := p.2.2.mem.enter })) := by
  have ub : ∀ {mt'}, TSomeUB (fun N => Func.traceCall (Step A) M N g args body
      { s with mem := s.mem.exit }) mt' →
      TSomeUB (fun N => Func.traceTail (Step A) M N g genv body s) mt' :=
    fun ⟨N, r, mt, hN, hle⟩ => ⟨N, r, mt, (Func.traceTail_iff_call hen).2 ⟨_, hN, rfl⟩, hle⟩
  rcases e₀ with ⟨_, _⟩ | ⟨_ | (⟨_, _⟩ | _), _, _⟩
  · exact ub h
  · trivial
  · rcases h with hu | ⟨N, v, k, mt, s₁, hN, hv, hmt, hs⟩
    · exact .inl (ub hu)
    · exact .inr ⟨N, v, k, mt, _, (Func.traceTail_iff_call hen).2 ⟨_, hN, rfl⟩, hv, hmt,
        TraceState.IsRefinedBy.enter hs⟩
  · trivial

variable {agree : TraceAgree d (TraceState Mem unit)}
  {G : TCfg d Mem unit → TCfg d Mem unit → Prop}
  {atCall : Func d → CallInputRel d (TraceState Mem unit)}

/-- Every return and UB of a tail call of the target is allowed by the
source's run of the same op, when every run of the target at a smaller
budget is (`ih`), from a pair of the guard `G`: the source's rule that picks
the callee hits UB first, or the source tail-calls the same symbol on
arguments that the target's refine, the guard's call, whose callee allows
the target's. -/
theorem Func.traceOps_tAllowed_tail [HooksDefault d (TraceM (Step A) (TraceState Mem unit))]
    {M M' : Module d}
    (hmono : ∀ g ∈ M.funcs, g.TraceOpsMonotone (Step A) (TraceState Mem unit) agree)
    (hcalls : TraceCallsRefined A Mem unit M M' atCall) (hG : TCfg.Guard A agree M M' G atCall)
    {n : Nat}
    (ih : ∀ m < n + 1, ∀ (f : Func d) (env env' : Env d) (os : List (Operation d))
      (s s' : TraceState Mem unit), f.TraceOpsMonotone (Step A) (TraceState Mem unit) agree →
      TraceMonotoneOps (Step A) (TraceState Mem unit) os agree → env.IsRefinedBy env' → s ⊑ s' →
      G ⟨f, env, os, s⟩ ⟨f, env', os, s'⟩ →
      ∀ e', Func.traceOps (Step A) M' m f env' os s' e' →
        TAllowed (fun N => Func.traceOps (Step A) M N f env os s) e')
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
    (hx : Func.traceTail (Step A) M' n' g' genv' body s₁' e) (hd : (e.after t₀').Done) :
    TAllowed (fun N => Func.traceOps (Step A) M N f env (o :: os) s) (e.after t₀') := by
  obtain ⟨args, hargs, hr⟩ := henv.operands hargs'
  have hok : ∀ x, M.tailCallable (sig o.op).tail f.results f.resultAttrsAll x = true →
      M'.tailCallable (sig o.op).tail f.results f.resultAttrsAll x = true :=
    Module.tailCallable_of_calls hcalls.1 (fun _ _ bb => ⟨bb.params, bb.results, bb.resultAttrs⟩) _ _ _
  rcases ht.source hr hS hok hpm with ⟨cargs, t₀, s₁, hc₀, hcr, ht₀, hs₁⟩ | ⟨hpc, r, t, hpu, htp⟩
  case inr =>
    refine TAllowed.of_someUB ⟨1, r, t, (Func.tStepPath_iff (TraceEnd.notStuck_error _ _)).2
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
  obtain ⟨e₀, he₀, rfl⟩ := (Func.traceTail_iff_call hen').1 hx
  have hd₀ : e₀.Done := by
    have := hd.of_after
    rcases e₀ with ⟨_, _⟩ | ⟨_ | (_ | _), _, _⟩ <;> first | trivial | exact this.elim
  obtain ⟨g₂, p, hg₂, hen, hm⟩ := hcalls.callee_allowed hmono hg' hcr
    (TraceState.IsRefinedBy.exit hs₁) (p' := (_, _)) hen'
    (fun heq => hsame (Option.some.inj (hg.symm.trans (heq ▸ hg'))))
    (fun g₃ hg₃ hne => by
      cases Option.some.inj (hg.symm.trans hg₃)
      exact hbox hne)
    (fun hgm hbm env env' h t t' ht' hGt e' he' =>
      ih _ (Nat.lt_succ_of_le ht.le.1) _ env env' _ t t' hgm hbm h ht' hGt e' he') he₀ hd₀
  cases Option.some.inj (hg.symm.trans hg₂)
  refine TAllowed.of_step (k := 0) (N₀ := n - n') (Step.actsOf_isRefinedBy ht₀)
    (fun N x hdx hx₁ => ?_) (hm.tailOfCall hen)
  rw [TraceEnd.addLeft_zero, show n - n' + N + 1 = N + (n - n') + 1 by omega]
  exact (Func.tStepPath_iff hdx.notStuck.after).2
    (.tail hreg hargs hT hos (hc₀.at N) hg hgr hen hx₁)

end Koan
