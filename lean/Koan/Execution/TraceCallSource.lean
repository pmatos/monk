import Koan.Execution.TraceStepPaths
import Koan.Execution.TraceCallPath

/-!
# The call of a target that refines a source's, in the traced layer

A call of the target, on operands that refine the source's and from a
traced state that refines the source's, is a call of the source too: to the
same symbol, with the same steps left for the callee, on arguments that the
target's refine, after acts that the target's refine one by one, from a
traced state that the target's refines. The callee that an op names is the
same in both. The rule that picks a callee (#48), when it is monotone and
the target can call each symbol that the source can, picks the same symbol
in the source after acts that the target's refine, or hits UB after acts
that the target's first show, refined. So does a tail call (#54), whose
callee runs in its caller's place, among the functions that the module can
tail-call. The way a callee ends in the target, in its frame or its caller's
place, is allowed by a way it ends in the source when its run of ops is.
-/

namespace Koan

open Memory

variable {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem] {B : Type} [HRefinement B B]
  {d : Dialect} [TyDenote d.Ty] [TyRefinement d.Ty]

/-- What a path of a source's run of ops ends with allows what a path of the
target's run ends with, in step: a return allows a return of values that
refine its own, with the same steps left, and running out of fuel allows
running out of fuel. -/
def Result.InStep : Except Stuck (Result (List (DVal d) × Nat)) →
    Except Stuck (Result (List (DVal d) × Nat)) → Prop
  | .ok (.ret (vs, k)), .ok (.ret (vs', k')) => vs ⊑ vs' ∧ k = k'
  | .ok .fuelExhausted, .ok .fuelExhausted => True
  | _, _ => False

/-- Leaving a frame keeps a way of ending allowing another. -/
theorem TraceEnd.Allows.exitFrame {γ γ' : Type} {r : γ → γ' → Prop} :
    ∀ {e : TraceEnd B (TraceState Mem unit) γ} {e' : TraceEnd B (TraceState Mem unit) γ'},
      TraceEnd.Allows r e e' →
      TraceEnd.Allows r (e.map fun p => (p.1, p.2.1, { p.2.2 with mem := p.2.2.mem.exit }))
        (e'.map fun p => (p.1, p.2.1, { p.2.2 with mem := p.2.2.mem.exit }))
  | .ok _, .ok _, h => ⟨h.1, h.2.1, TraceState.IsRefinedBy.exit h.2.2⟩
  | .error _, .ok _, h => h
  | .error _, .error _, h => h
  | .ok _, .error _, h => h.elim

/-- A tail call's leaving a frame and entering an empty one keeps a way of
ending allowing another. -/
theorem TraceEnd.Allows.exitEnter {γ γ' : Type} {r : γ → γ' → Prop} :
    ∀ {e : TraceEnd B (TraceState Mem unit) γ} {e' : TraceEnd B (TraceState Mem unit) γ'},
      TraceEnd.Allows r e e' →
      TraceEnd.Allows r (e.map fun p => (p.1, p.2.1, { p.2.2 with mem := p.2.2.mem.exit.enter }))
        (e'.map fun p => (p.1, p.2.1, { p.2.2 with mem := p.2.2.mem.exit.enter }))
  | .ok _, .ok _, h => ⟨h.1, h.2.1, TraceState.IsRefinedBy.enter (TraceState.IsRefinedBy.exit h.2.2)⟩
  | .error _, .ok _, h => h
  | .error _, .error _, h => h
  | .ok _, .error _, h => h.elim

/-- UB after the acts `t` of an op, then the source's path ends there, allows
every way the target goes on after acts refining `t`'s. -/
theorem TraceEnd.Allows.ub_prefix {r : String} {t t' : List B}
    (h : List.IsRefinedPrefix t t')
    (e' : TraceEnd B (TraceState Mem unit) (Except Stuck (Result (List (DVal d) × Nat)))) :
    TraceEnd.Allows Result.InStep (.error (r, t)) (e'.after t') := by
  show List.IsRefinedPrefix t (e'.after t').trace
  rw [TraceEnd.trace_after]
  exact h.append_right _

variable [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d (TraceM B (TraceState Mem unit))]
  [DialectExtCall d (TraceM B (TraceState Mem unit))]

/-- The way a call's callee ends, in its frame, in the target is allowed by a
way it ends in the source, when the callee's run of ops from a traced state
with a frame entered is, and the hooks are the defaults. -/
theorem Func.traceCall_allowed [HooksDefault d (TraceM B (TraceState Mem unit))] {M : Module d}
    {n : Nat} {g : Func d} {args args' : List (DVal d)} {genv genv' : Env d}
    {body : List (Operation d)} {s s' : TraceState Mem unit}
    (hen : g.enter args = .ok (body, genv)) (hen' : g.enter args' = .ok (body, genv'))
    (h : ∀ e', Func.traceOps B M n g genv' body { s' with mem := s'.mem.enter } e' →
      TraceEnd.NotStuck e' → ∃ e, Func.traceOps B M n g genv body { s with mem := s.mem.enter } e ∧
        TraceEnd.Allows Result.InStep e e')
    {e' : TraceEnd B (TraceState Mem unit) (Except Stuck (Result (List (DVal d) × Nat)))}
    (he' : Func.traceCall B M n g args' body s' e') (hne : TraceEnd.NotStuck e') :
    ∃ e, Func.traceCall B M n g args body s e ∧ TraceEnd.Allows Result.InStep e e' := by
  obtain ⟨e₁', he₁', rfl⟩ := (Func.traceCall_iff_default hen').1 he'
  have hne₁ : TraceEnd.NotStuck e₁' := by
    rintro st t s₁ rfl
    exact hne st t _ rfl
  obtain ⟨e₁, he₁, hle⟩ := h e₁' he₁' hne₁
  exact ⟨_, (Func.traceCall_iff_default hen).2 ⟨e₁, he₁, rfl⟩, hle.exitFrame⟩

/-- The way a tail call's callee ends, in its caller's place, in the target
is allowed by a way it ends in the source, when the callee's run of ops from
a traced state with its caller's frame left and a fresh one entered is. -/
theorem Func.traceTail_allowed {M : Module d} {n : Nat} {g : Func d} {genv genv' : Env d}
    {body : List (Operation d)} {s s' : TraceState Mem unit}
    (h : ∀ e', Func.traceOps B M n g genv' body { s' with mem := s'.mem.exit.enter } e' →
      TraceEnd.NotStuck e' →
      ∃ e, Func.traceOps B M n g genv body { s with mem := s.mem.exit.enter } e ∧
        TraceEnd.Allows Result.InStep e e')
    {e' : TraceEnd B (TraceState Mem unit) (Except Stuck (Result (List (DVal d) × Nat)))}
    (he' : Func.traceTail B M n g genv' body s' e') (hne : TraceEnd.NotStuck e') :
    ∃ e, Func.traceTail B M n g genv body s e ∧ TraceEnd.Allows Result.InStep e e' := by
  obtain ⟨e₁', he₁', rfl⟩ := (TraceM.run_inTail _ _ _).1 he'
  have hne₁ : TraceEnd.NotStuck e₁' := by
    rintro st t s₁ rfl
    exact hne st t _ rfl
  obtain ⟨e₁, he₁, hle⟩ := h e₁' he₁' hne₁
  exact ⟨_, (TraceM.run_inTail _ _ _).2 ⟨e₁, he₁, rfl⟩, hle.exitEnter⟩


omit [DialectExtCall d (TraceM B (TraceState Mem unit))] in
/-- A call of the target, on operands that refine the source's, from a
traced state that refines the source's, is a call of the source to the same
symbol on arguments that the target's refine, after acts that the target's
refine one by one, from a traced state that the target's refines; or the
source's rule that picks the callee hits UB after acts that the target's
first show, refined. It asks that the rule be monotone, and that the target
can call each symbol that the source can. -/
theorem Func.TCallsAt.source {M M' : Module d} {o : Operation d}
    {args args' : HVector toType (sig o.op)} (hr : args.Forall₂ TyRefinement.IsRefinedBy args')
    {s s' : TraceState Mem unit} (hS : s ⊑ s')
    (hok : ∀ ts rs x, M.callable ts rs x = true → M'.callable ts rs x = true)
    (hpm : callee? o.op = some .picked →
      OpTracePickMonotone (B := B) (σ := TraceState Mem unit) o.op)
    {n n' : Nat} {sym : Name} {ts : List d.Ty} {cargs' : HVector toType ts} {t₀' : List B}
    {s₁' : TraceState Mem unit} (h : Func.TCallsAt M' o args' s' n sym ts cargs' n' t₀' s₁') :
    (∃ (cargs : HVector toType ts) (t₀ : List B) (s₁ : TraceState Mem unit),
      Func.TCallsAt M o args s n sym ts cargs n' t₀ s₁ ∧
        cargs.Forall₂ TyRefinement.IsRefinedBy cargs' ∧ t₀ ⊑ t₀' ∧ s₁ ⊑ s₁') ∨
    (callee? o.op = some .picked ∧ ∃ (r : String) (t : List B),
      DialectDenote.pick (m := TraceM B (TraceState Mem unit)) o.op
        (M.callable (sig o.op).tail (returnTypes o.op)) args s (.error (r, t)) ∧
      List.IsRefinedPrefix t t₀') := by
  cases h with
  | fixed hc => exact .inl ⟨args, [], s, .fixed hc, hr, trivial, hS⟩
  | picked hc hs =>
    obtain ⟨e, he, hle⟩ := hpm hc _ _ (hok _ _) args args' hr s s' hS _ hs
    match e, he, hle with
    | .ok (_, t₀, s₁), he, ⟨rfl, ht, hs₁⟩ =>
      exact .inl ⟨args.tail, t₀, s₁, .picked hc he, hr.tail, ht, hs₁⟩
    | .error (r, t), he, hle => exact .inr ⟨hc, r, t, he, hle⟩

omit [DialectExtCall d (TraceM B (TraceState Mem unit))] in
/-- A tail call of the target, on operands that refine the source's, from a
traced state that refines the source's, is a tail call of the source to the
same symbol on arguments that the target's refine, after acts that the
target's refine one by one, from a traced state that the target's refines;
or the source's rule that picks the callee hits UB after acts that the
target's first show, refined. It asks that the rule be monotone, and that
the target can tail-call each symbol that the source can. -/
theorem Func.TTailsAt.source {M M' : Module d} {f : Func d} {o : Operation d}
    {args args' : HVector toType (sig o.op)} (hr : args.Forall₂ TyRefinement.IsRefinedBy args')
    {s s' : TraceState Mem unit} (hS : s ⊑ s')
    (hok : ∀ x, M.tailCallable (sig o.op).tail f.results f.resultAttrsAll x = true →
      M'.tailCallable (sig o.op).tail f.results f.resultAttrsAll x = true)
    (hpm : callee? o.op = some .picked →
      OpTracePickMonotone (B := B) (σ := TraceState Mem unit) o.op)
    {n n' : Nat} {sym : Name} {ts : List d.Ty} {cargs' : HVector toType ts} {t₀' : List B}
    {s₁' : TraceState Mem unit} (h : Func.TTailsAt M' f o args' s' n sym ts cargs' n' t₀' s₁') :
    (∃ (cargs : HVector toType ts) (t₀ : List B) (s₁ : TraceState Mem unit),
      Func.TTailsAt M f o args s n sym ts cargs n' t₀ s₁ ∧
        cargs.Forall₂ TyRefinement.IsRefinedBy cargs' ∧ t₀ ⊑ t₀' ∧ s₁ ⊑ s₁') ∨
    (callee? o.op = some .picked ∧ ∃ (r : String) (t : List B),
      DialectDenote.pick (m := TraceM B (TraceState Mem unit)) o.op
        (M.tailCallable (sig o.op).tail f.results f.resultAttrsAll) args s (.error (r, t)) ∧
      List.IsRefinedPrefix t t₀') := by
  cases h with
  | fixed hc => exact .inl ⟨args, [], s, .fixed hc, hr, trivial, hS⟩
  | picked hc hs =>
    obtain ⟨e, he, hle⟩ := hpm hc _ _ hok args args' hr s s' hS _ hs
    match e, he, hle with
    | .ok (_, t₀, s₁), he, ⟨rfl, ht, hs₁⟩ =>
      exact .inl ⟨args.tail, t₀, s₁, .picked hc he, hr.tail, ht, hs₁⟩
    | .error (r, t), he, hle => exact .inr ⟨hc, r, t, he, hle⟩

/-- The external-call rule for the symbol that an op calls, on the types of
its arguments, is monotone when it is for each callee that the op names, and
for each symbol on its operands but the first when its callee is picked. -/
theorem Func.TCallsAt.extMonotone {M : Module d} {o : Operation d}
    {args : HVector toType (sig o.op)} {s : TraceState Mem unit} {n n' : Nat} {sym : Name}
    {ts : List d.Ty} {cargs : HVector toType ts} {t₀ : List B} {s₁ : TraceState Mem unit}
    {agree : TraceAgree d (TraceState Mem unit)}
    (h : Func.TCallsAt M o args s n sym ts cargs n' t₀ s₁) (hT : isTerminator o.op = false)
    (hops : TraceMonotoneOps B (TraceState Mem unit) [o] agree) :
    ExtTraceMonotone (B := B) (σ := TraceState Mem unit) sym ts (returnTypes o.op) agree.external := by
  cases h with
  | fixed hc => exact (hops o List.mem_cons_self).2.1 hT _ hc
  | picked hc => exact ((hops o List.mem_cons_self).2.2 hc).2 hT sym

end Koan
