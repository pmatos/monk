import Koan.Execution.TraceGuard

/-!
# Entering callees under a trace guard

A call of the same function in the two modules continues inside the caller's
guard. At a replaced function the selected arguments and states must meet
the entry condition of its black box.
-/

namespace Koan

open Memory

variable {A : Type} [HRefinement A A] {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem]
  {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d (TraceM (Step A) (TraceState Mem unit))]
  [DialectExtCall d (TraceM (Step A) (TraceState Mem unit))] [TyRefinement d.Ty]

variable {agree : CallInputRel d (TraceState Mem unit)}
  {G : TCfg d Mem unit → TCfg d Mem unit → Prop}

variable {atCall : Func d → CallInputRel d (TraceState Mem unit)}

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
      (M'.func? sym = M.func? sym → ∀ env, g'.enter ca₂.toDVals = .ok (body, env) →
        G ⟨g', env, body, { s₂ with mem := s₂.mem.enter }⟩ ⟨g', env', body, { s' with mem := s'.mem.enter }⟩) ∧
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
induction `ih`, from the callee's entry paired in the guard `G`, or a black
box. The induction is asked only of a function of the source module, whose
ops are monotone, from the ops of its entry block. -/
theorem TraceCallsRefined.callee_allowed {M M' : Module d}
    (hc : TraceCallsRefined A Mem unit M M' atCall)
    (hmono : ∀ g ∈ M.funcs, g.TraceOpsMonotone (Step A) (TraceState Mem unit) agree)
    {sym : Name} {g₀ : Func d} (hg' : M'.func? sym = some g₀) {ts : List d.Ty}
    {args args' : HVector toType ts} (hr : args.Forall₂ TyRefinement.IsRefinedBy args')
    {s s' : TraceState Mem unit} (hs : s ⊑ s') {p' : List (Operation d) × Env d}
    (hen' : g₀.enter args'.toDVals = .ok p')
    (hG : M'.func? sym = M.func? sym → ∀ genv, g₀.enter args.toDVals = .ok (p'.1, genv) →
      G ⟨g₀, genv, p'.1, { s with mem := s.mem.enter }⟩ ⟨g₀, p'.2, p'.1, { s' with mem := s'.mem.enter }⟩)
    (hbox : ∀ g, M.func? sym = some g → g ≠ g₀ → atCall g args.toDVals s args'.toDVals s')
    {n : Nat}
    (ih : g₀.TraceOpsMonotone (Step A) (TraceState Mem unit) agree →
      TraceMonotoneOps (Step A) (TraceState Mem unit) p'.1 agree → ∀ (env env' : Env d),
      env.IsRefinedBy env' → ∀ (t t' : TraceState Mem unit), t ⊑ t' →
      G ⟨g₀, env, p'.1, t⟩ ⟨g₀, env', p'.1, t'⟩ →
      ∀ e', Func.traceOps (Step A) M' n g₀ env' p'.1 t' e' →
        TAllowed (fun N => Func.traceOps (Step A) M N g₀ env p'.1 t) e')
    {e' : TraceEnd (Step A) (TraceState Mem unit) (Except Stuck (Result (List (DVal d) × Nat)))}
    (he' : Func.traceCall (Step A) M' n g₀ p'.2 p'.1 s' e') (hd : e'.Done) :
    ∃ g p, M.func? sym = some g ∧ g.enter args.toDVals = .ok p ∧
      TAllowed (fun N => Func.traceCall (Step A) M N g p.2 p.1 s) e' := by
  by_cases hsame : M'.func? sym = M.func? sym
  · obtain ⟨genv, hen, hgenv⟩ := Func.enter_isRefinedBy (HVector.toDVals_isRefinedBy hr) hen'
    have hg : M.func? sym = some g₀ := hsame ▸ hg'
    have hf := hmono g₀ (List.mem_of_find?_eq_some hg)
    exact ⟨g₀, (p'.1, genv), hg, hen, Func.traceCall_tAllowed
      (fun e₀ he₀ => ih hf (hf.enter hen') genv p'.2 hgenv _ _ (TraceState.IsRefinedBy.enter hs)
        (hG hsame genv hen) e₀ he₀) he'⟩
  · obtain ⟨g, g', hg, hg'', bb⟩ := (hc.1 sym).resolve_left hsame
    rw [hg''] at hg'
    cases hg'
    obtain ⟨p, hen, hm⟩ := bb.allowed hr hs (hbox g hg (fun heq => hsame (hg''.trans ((heq ▸ hg).symm)))) hen' he' hd
    exact ⟨g, p, hg, hen, hm⟩

end Koan
