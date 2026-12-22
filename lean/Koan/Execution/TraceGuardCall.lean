import Koan.Execution.TraceGuard
import Koan.Execution.TraceHooksMonotone

/-!
# Entering callees under a trace guard

A call of the same function in the two modules continues inside the caller's
guard. At a replaced function the selected arguments and states must meet
the entry condition of its black box. A step of a frame that the source
takes goes on as the source's run of the ops after it
(`TCfg.Next.tAllowed`).
-/

namespace Koan

open Memory

variable {A : Type} [HRefinement A A] {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem]
  {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d (TraceM (Step A) (TraceState Mem unit))]
  [DialectExtCall d (TraceM (Step A) (TraceState Mem unit))] [TyRefinement d.Ty]

variable {agree : TraceAgree d (TraceState Mem unit)}
  {G : TCfg d Mem unit → TCfg d Mem unit → Prop}

variable {atCall : Func d → CallInputRel d (TraceState Mem unit)}

/-- A path of the configuration that a step of a frame goes on to, allowing
the target's path, gives one of the configuration, allowing the target's
path after acts that refine the step's: the step, then the path. -/
theorem TCfg.Next.tAllowed {Q : Prop} {c c₁ : TCfg d Mem unit} {t t' : List (Step A)} {F : Nat}
    (h : TCfg.Next A M c c₁ t F) (ht : Step.actsOf t ⊑ Step.actsOf t')
    {e' : TraceEnd (Step A) (TraceState Mem unit) (Except Stuck (Result (List (DVal d) × Nat)))}
    (ha : TAllowedExit Q (fun N => Func.traceOps (Step A) M N c₁.f c₁.env c₁.os c₁.s) e') :
    TAllowedExit Q (fun N => Func.traceOps (Step A) M N c.f c.env c.os c.s) (e'.after t') := by
  cases h with
  | denote hreg hargs hT hc hx hlen =>
    refine TAllowedExit.of_step (k := 0) (N₀ := 0) ht (fun N x hd hx₁ => ?_) ha
    rw [TraceEnd.addLeft_zero, Nat.zero_add]
    exact (Func.tStepPath_iff hd.notStuck.after).2 (.denote hreg hargs hT hc hx hlen hx₁)
  | goto hreg hargs hT hos hx hj hc =>
    refine TAllowedExit.of_step (k := 0) (N₀ := 0) ht (fun N x hd hx₁ => ?_) ha
    rw [TraceEnd.addLeft_zero, Nat.zero_add]
    exact (Func.tStepPath_iff hd.notStuck.after).2 (.goto hreg hargs hT hos hx hj hx₁ hc)
  | @ext _ _ _ _ _ _ _ _ δ _ _ _ _ _ _ hreg hargs hT hc hg hd hx hty hlen =>
    refine TAllowedExit.of_step (k := 0) (N₀ := δ) ht (fun N x hdn hx₁ => ?_) ha
    rw [TraceEnd.addLeft_zero, ← TraceEnd.after_after, show δ + N + 1 = N + δ + 1 by omega]
    have hc' := hc.at N
    rw [Nat.sub_zero] at hc'
    exact (Func.tStepPath_iff hdn.notStuck.after.after).2 (.ext hreg hargs hT hc' hg hd hx hty hlen hx₁)
  | @ret _ _ _ _ _ _ _ _ δ _ _ _ _ _ _ _ U k _ _ hreg hargs hT hc hg hen hx hty hlen =>
    refine TAllowedExit.of_step (k := min k U) (N₀ := U + δ) ht (fun N x hdn hx₁ => ?_) ha
    have hcall := Func.traceCall_up N U hx trivial
    have hrest := Func.traceOps_up (min k U) N _ _ _ _ _ hx₁ hdn
    have hmin : min (k + N) (U + N) = N + min k U := by
      rw [Nat.add_min_add_right, Nat.add_comm]
    have hc' := hc.at (U + N)
    rw [Nat.sub_zero] at hc'
    rw [← TraceEnd.after_after, show U + δ + N + 1 = U + N + δ + 1 by omega]
    exact (Func.tStepPath_iff ((hdn.addLeft _).notStuck.after.after)).2
      (.callRet hreg hargs hT hc' hg hen hcall hty hlen (hmin ▸ hrest))

/-- Pick the source call once. Equal callees share the caller's guard at
entry. Different callees meet the black box's entry condition instead. -/
theorem TCfg.Guard.call {M M' : Module d} (hG : TCfg.Guard A agree M M' G atCall)
    (hcalls : TraceCallsRefined A Mem unit M M' atCall) {c c' : TCfg d Mem unit}
    {o : Operation d} {os : List (Operation d)} {args args' : HVector toType (sig o.op)}
    {n n' : Nat} {sym : Name} {ts : List d.Ty} {ca ca' : HVector toType ts}
    {t t' : List (Step A)} {s s' : TraceState Mem unit} {g' : Func d}
    {body : List (Operation d)} {env' : Env d}
    (hGc : G c c') (hos : c.os = o :: os) (hos' : c'.os = o :: os)
    (ha : c.env.operands (sig o.op) o.operands = .ok args)
    (ha' : c'.env.operands (sig o.op) o.operands = .ok args') (hreg : o.ownsCoreRegion = false)
    (hT : isTerminator o.op = false)
    (hc' : Func.TCallsAt M' o args' c'.s n sym ts ca' n' t' s') (hg' : M'.func? sym = some g')
    (hen' : g'.enter ca'.toDVals = .ok (body, env')) (hc : Func.TCallsAt M o args c.s n sym ts ca n' t s)
    (hr : ca.Forall₂ TyRefinement.IsRefinedBy ca') (ht : t ⊑ t') (hs : s ⊑ s') :
    ∃ (ca₂ : HVector toType ts) (t₂ : List (Step A)) (s₂ : TraceState Mem unit),
      Func.TCallsAt M o args c.s n sym ts ca₂ n' t₂ s₂ ∧
      ca₂.Forall₂ TyRefinement.IsRefinedBy ca' ∧ t₂ ⊑ t' ∧ s₂ ⊑ s' ∧
      (M'.func? sym = M.func? sym → ∀ t u env t' u' env', Func.TEnters (Step A) g' ca₂.toDVals s₂ t u env →
        Func.TEnters (Step A) g' ca'.toDVals s' t' u' env' → env.IsRefinedBy env' → u ⊑ u' →
        G ⟨g', env, body, u⟩ ⟨g', env', body, u'⟩) ∧
      (∀ g, M.func? sym = some g → g ≠ g' → atCall g ca₂.toDVals s₂ ca'.toDVals s') := by
  have found : ∃ g, M.func? sym = some g := by
    rcases hcalls.1 sym with heq | ⟨g, _, hg, _⟩
    · exact ⟨g', heq ▸ hg'⟩
    · exact ⟨g, hg⟩
  obtain ⟨g, hg⟩ := found
  obtain ⟨ca₂, t₂, s₂, hc₂, hr₂, ht₂, hs₂, hsame, hbox⟩ :=
    hG.enter hGc hos hos' ha ha' hreg hT hc' hg hg' hen' ⟨ca, t, s, hc, hr, ht, hs⟩
  refine ⟨ca₂, t₂, s₂, hc₂, hr₂, ht₂, hs₂, ?_, ?_⟩
  · intro heq
    exact hsame (Option.some.inj (hg.symm.trans (heq ▸ hg')))
  · intro g₀ hg₀
    cases Option.some.inj (hg.symm.trans hg₀)
    exact hbox

/-- A return or UB of a call's callee in the target, in its frame, is
allowed by the source's callee in its frame: the same function, by the
induction `ih`, which compares traced states once the callee's frame is
left when `Q` makes the target's functions do the default at their places,
as the call leaves it, from the callee's
entries paired in the guard `G`, with monotone hooks, or a black box. The induction is asked only of a function of the source module, whose
ops are monotone, from the ops of its entry block. -/
theorem TraceCallsRefined.callee_allowed (hm : HooksTraceMonotone (Step A) (TraceState Mem unit) d)
    {Q : Prop} {M M' : Module d} (hQ : Q → M'.HooksDefaultOn (TraceM (Step A) (TraceState Mem unit)))
    (hc : TraceCallsRefined A Mem unit M M' atCall)
    (hmono : ∀ g ∈ M.funcs, g.TraceOpsMonotone (Step A) (TraceState Mem unit) agree)
    {sym : Name} {g₀ : Func d} (hg' : M'.func? sym = some g₀) {ts : List d.Ty}
    {args args' : HVector toType ts} (hr : args.Forall₂ TyRefinement.IsRefinedBy args')
    {s s' : TraceState Mem unit} (hs : s ⊑ s') {p' : List (Operation d) × Env d}
    (hen' : g₀.enter args'.toDVals = .ok p')
    (hG : M'.func? sym = M.func? sym → ∀ t u env t' u' env', Func.TEnters (Step A) g₀ args.toDVals s t u env →
      Func.TEnters (Step A) g₀ args'.toDVals s' t' u' env' → env.IsRefinedBy env' → u ⊑ u' →
      G ⟨g₀, env, p'.1, u⟩ ⟨g₀, env', p'.1, u'⟩)
    (hbox : ∀ g, M.func? sym = some g → g ≠ g₀ → atCall g args.toDVals s args'.toDVals s')
    {n : Nat}
    (ih : g₀.TraceOpsMonotone (Step A) (TraceState Mem unit) agree →
      TraceMonotoneOps (Step A) (TraceState Mem unit) p'.1 agree → ∀ (env env' : Env d),
      env.IsRefinedBy env' → ∀ (t t' : TraceState Mem unit), t ⊑ t' →
      G ⟨g₀, env, p'.1, t⟩ ⟨g₀, env', p'.1, t'⟩ →
      ∀ e', Func.traceOps (Step A) M' n g₀ env' p'.1 t' e' →
        TAllowedExit Q (fun N => Func.traceOps (Step A) M N g₀ env p'.1 t) e')
    {e' : TraceEnd (Step A) (TraceState Mem unit) (Except Stuck (Result (List (DVal d) × Nat)))}
    (he' : Func.traceCall (Step A) M' n g₀ args'.toDVals p'.1 s' e') (hd : e'.Done) :
    ∃ g p, M.func? sym = some g ∧ g.enter args.toDVals = .ok p ∧
      TAllowed (fun N => Func.traceCall (Step A) M N g args.toDVals p.1 s) e' := by
  by_cases hsame : M'.func? sym = M.func? sym
  · obtain ⟨genv, hen, -⟩ := Func.enter_isRefinedBy (HVector.toDVals_isRefinedBy hr) hen'
    have hg : M.func? sym = some g₀ := hsame ▸ hg'
    have hf := hmono g₀ (List.mem_of_find?_eq_some hg)
    exact ⟨g₀, (p'.1, genv), hg, hen, Func.traceCall_tAllowed hm (fun h => (hQ h).func hg') (HVector.toDVals_isRefinedBy hr) hs
      (fun t u env t' u' env' hE hE' henv hu e₀ he₀ => ih hf (hf.enter hen') env env' henv u u' hu
        (hG hsame t u env t' u' env' hE hE' henv hu) e₀ he₀) he'⟩
  · obtain ⟨g, g', hg, hg'', bb⟩ := (hc.1 sym).resolve_left hsame
    rw [hg''] at hg'
    cases hg'
    obtain ⟨p, hen, hm⟩ := bb.allowed hr hs (hbox g hg (fun heq => hsame (hg''.trans ((heq ▸ hg).symm)))) hen' he' hd
    exact ⟨g, p, hg, hen, hm⟩

end Koan
