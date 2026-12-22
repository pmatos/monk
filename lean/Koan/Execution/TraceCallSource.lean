import Koan.Execution.TraceStepPaths
import Koan.Execution.TraceCallPath
import Koan.Execution.TraceHooksMonotone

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

/-- The way a call ends, in the target, is allowed by a way it ends in the
source, on arguments that the target's refine and from a traced state that
the target's refines, when the places of a call are monotone in the traced
layer and the callee's runs of ops are, on arguments and from traced states
that refine others. -/
theorem Func.traceCall_allowed (hm : HooksTraceMonotone B (TraceState Mem unit) d) {M : Module d}
    {n : Nat} {g : Func d} {args args' : List (DVal d)} {body : List (Operation d)}
    {s s' : TraceState Mem unit} (hargs : args ⊑ args') (hS : s ⊑ s')
    (h : ∀ (a a' : List (DVal d)) (u u' : TraceState Mem unit), a ⊑ a' → u ⊑ u' → ∀ e',
      Func.traceOps B M n g (g.bindParams a') body u' e' → TraceEnd.NotStuck e' →
      ∃ e, Func.traceOps B M n g (g.bindParams a) body u e ∧ TraceEnd.Allows Result.InStep e e')
    {e' : TraceEnd B (TraceState Mem unit) (Except Stuck (Result (List (DVal d) × Nat)))}
    (hx : Func.traceCall B M n g args' body s' e') (hne : TraceEnd.NotStuck e') :
    ∃ e, Func.traceCall B M n g args body s e ∧ TraceEnd.Allows Result.InStep e e' := by
  have mk := fun {e : TraceEnd B (TraceState Mem unit) (Except Stuck (Result (List (DVal d) × Nat)))}
    (h : Func.TCallPath M n g args body s e) => Func.traceCall_iff.2 h
  have hsl := hm.resultSlots g.resultAttrsAll g.results s s' hS
  -- The places before the callee's ops, in step: UB of the source's first,
  -- or the same slots and arguments that the target's refine.
  have before : ∀ {slots : List (Option (DVal d))} {t₁' : List B} {s₁' : TraceState Mem unit}
      {a' : List (DVal d)} {t₂' : List B} {s₂' : TraceState Mem unit}
      {x' : TraceEnd B (TraceState Mem unit) (Except Stuck (Result (List (DVal d) × Nat)))},
      resultSlots (m := TraceM B (TraceState Mem unit)) g.resultAttrsAll g.results s'
        (.ok (slots, t₁', s₁')) →
      enterArgs (m := TraceM B (TraceState Mem unit)) g.paramAttrsAll args'
        { s₁' with mem := s₁'.mem.enter } (.ok (a', t₂', s₂')) →
      (∃ e, Func.traceCall B M n g args body s e ∧
        TraceEnd.Allows Result.InStep e (TraceEnd.after t₁' (x'.after t₂'))) ∨
      ∃ t₁ s₁ a t₂ s₂, resultSlots (m := TraceM B (TraceState Mem unit)) g.resultAttrsAll g.results s
        (.ok (slots, t₁, s₁)) ∧
        enterArgs (m := TraceM B (TraceState Mem unit)) g.paramAttrsAll args
          { s₁ with mem := s₁.mem.enter } (.ok (a, t₂, s₂)) ∧
        t₁ ⊑ t₁' ∧ a ⊑ a' ∧ t₂ ⊑ t₂' ∧ s₂ ⊑ s₂' := by
    intro slots t₁' s₁' a' t₂' s₂' x' hs' he'
    obtain ⟨e₁, hs, hle₁⟩ := hsl _ hs'
    rcases e₁ with ⟨r₁, t₁⟩ | ⟨slots₁, t₁, s₁⟩
    · exact .inl ⟨_, mk (.slotUB hs), TraceEnd.Allows.ub_prefix hle₁ _⟩
    obtain ⟨rfl, ht₁, hs₁⟩ := hle₁
    obtain ⟨e₂, he, hle₂⟩ := hm.enterArgs g.paramAttrsAll hargs _ _
      (TraceState.IsRefinedBy.enter hs₁) _ he'
    rcases e₂ with ⟨r₂, t₂⟩ | ⟨a, t₂, s₂⟩
    · exact .inl ⟨_, mk (.enterUB hs he),
        TraceEnd.Allows.after ht₁ (TraceEnd.Allows.ub_prefix hle₂ _)⟩
    obtain ⟨ha, ht₂, hs₂⟩ := hle₂
    exact .inr ⟨t₁, s₁, a, t₂, s₂, hs, he, ht₁, ha, ht₂, hs₂⟩
  cases Func.traceCall_iff.1 hx with
  | slotUB hs' =>
    obtain ⟨e₁, hs, hle₁⟩ := hsl _ hs'
    rcases e₁ with ⟨r₁, t₁⟩ | ⟨_, _, _⟩
    · exact ⟨_, mk (.slotUB hs), hle₁⟩
    · exact hle₁.elim
  | enterUB hs' he' =>
    obtain ⟨e₁, hs, hle₁⟩ := hsl _ hs'
    rcases e₁ with ⟨r₁, t₁⟩ | ⟨slots₁, t₁, s₁⟩
    · exact ⟨_, mk (.slotUB hs), TraceEnd.Allows.ub_prefix hle₁ (.error (_, _))⟩
    obtain ⟨rfl, ht₁, hs₁⟩ := hle₁
    obtain ⟨e₂, he, hle₂⟩ := hm.enterArgs g.paramAttrsAll hargs _ _
      (TraceState.IsRefinedBy.enter hs₁) _ he'
    rcases e₂ with ⟨r₂, t₂⟩ | ⟨_, _, _⟩
    · exact ⟨_, mk (.enterUB hs he), List.IsRefinedPrefix.append_left ht₁ hle₂⟩
    · exact hle₂.elim
  | @body slots t₁' s₁' a' t₂' s₂' e₁' hs' he' hr' hne₁' =>
    rcases before (x' := e₁'.map fun r =>
        (r.1, r.2.1, ({ r.2.2 with mem := r.2.2.mem.exit } : TraceState Mem unit))) hs' he' with
      ⟨e, he, hle⟩ | ⟨t₁, s₁, a, t₂, s₂, hs, he, ht₁, ha, ht₂, hs₂⟩
    · refine ⟨e, he, ?_⟩
      rcases e₁' with ⟨_, _⟩ | ⟨_, _, _⟩ <;> exact hle
    have hns : TraceEnd.NotStuck e₁' := by
      rintro st t s₃ rfl
      exact hne st _ _ rfl
    obtain ⟨e₁, hr, hle₁⟩ := h a a' s₂ s₂' ha hs₂ _ hr' hns
    have hne₁ : ∀ p t s₃, e₁ ≠ .ok (.ok (.ret p), t, s₃) := by
      rintro p t s₃ rfl
      rcases e₁' with ⟨_, _⟩ | ⟨(_ | (_ | _)), _, _⟩
      · exact hle₁.elim
      · exact hle₁.1.elim
      · exact hne₁' _ _ _ rfl
      · exact hle₁.1.elim
    exact ⟨_, mk (.body hs he hr hne₁),
      TraceEnd.Allows.after ht₁ (TraceEnd.Allows.exitFrame (TraceEnd.Allows.after ht₂ hle₁))⟩
  | @leaveUB slots t₁' s₁' a' t₂' s₂' vs' k t₃' s₃' r t hs' he' hr' hl' =>
    rcases before (x' := .error (r, t₃' ++ t)) hs' he' with
      ⟨e, he, hle⟩ | ⟨t₁, s₁, a, t₂, s₂, hs, he, ht₁, ha, ht₂, hs₂⟩
    · exact ⟨e, he, hle⟩
    obtain ⟨e₁, hr, hle₁⟩ := h a a' s₂ s₂' ha hs₂ _ hr' (TraceEnd.notStuck_ok _ _ _)
    rcases e₁ with ⟨r₁, t₃⟩ | ⟨y, t₃, s₃⟩
    · exact ⟨_, mk (.body hs he hr fun _ _ _ h => nomatch h), List.IsRefinedPrefix.append_left ht₁
        (List.IsRefinedPrefix.append_left ht₂ (List.IsRefinedPrefix.append_right hle₁ _))⟩
    rcases y with _ | (_ | ⟨vs, k₀⟩) <;> try exact hle₁.1.elim
    obtain ⟨⟨hvs, rfl⟩, ht₃, hs₃⟩ := hle₁
    obtain ⟨e₄, hl, hle₄⟩ := hm.leaveResults g.resultAttrsAll slots hvs _ _ hs₃ _ hl'
    rcases e₄ with ⟨r₄, t₄⟩ | ⟨_, _, _⟩
    · exact ⟨_, mk (.leaveUB hs he hr hl), List.IsRefinedPrefix.append_left ht₁
        (List.IsRefinedPrefix.append_left ht₂ (List.IsRefinedPrefix.append_left ht₃ hle₄))⟩
    · exact hle₄.elim
  | @ret slots t₁' s₁' a' t₂' s₂' vs' k t₃' s₃' ws' t₄' s₄' hs' he' hr' hl' =>
    rcases before (x' := .ok (.ok (.ret (ws', k)), t₃' ++ t₄', { s₄' with mem := s₄'.mem.exit }))
        hs' he' with
      ⟨e, he, hle⟩ | ⟨t₁, s₁, a, t₂, s₂, hs, he, ht₁, ha, ht₂, hs₂⟩
    · exact ⟨e, he, hle⟩
    obtain ⟨e₁, hr, hle₁⟩ := h a a' s₂ s₂' ha hs₂ _ hr' (TraceEnd.notStuck_ok _ _ _)
    rcases e₁ with ⟨r₁, t₃⟩ | ⟨y, t₃, s₃⟩
    · exact ⟨_, mk (.body hs he hr fun _ _ _ h => nomatch h), List.IsRefinedPrefix.append_left ht₁
        (List.IsRefinedPrefix.append_left ht₂ (List.IsRefinedPrefix.append_right hle₁ _))⟩
    rcases y with _ | (_ | ⟨vs, k₀⟩) <;> try exact hle₁.1.elim
    obtain ⟨⟨hvs, rfl⟩, ht₃, hs₃⟩ := hle₁
    obtain ⟨e₄, hl, hle₄⟩ := hm.leaveResults g.resultAttrsAll slots hvs _ _ hs₃ _ hl'
    rcases e₄ with ⟨r₄, t₄⟩ | ⟨ws, t₄, s₄⟩
    · exact ⟨_, mk (.leaveUB hs he hr hl), List.IsRefinedPrefix.append_left ht₁
        (List.IsRefinedPrefix.append_left ht₂ (List.IsRefinedPrefix.append_left ht₃ hle₄))⟩
    obtain ⟨hws, ht₄, hs₄⟩ := hle₄
    exact ⟨_, mk (.ret hs he hr hl), ⟨hws, rfl⟩,
      List.IsRefinedBy.append ht₁ (List.IsRefinedBy.append ht₂ (List.IsRefinedBy.append ht₃ ht₄)),
      TraceState.IsRefinedBy.exit hs₄⟩

/-- The way a tail call ends in the target is allowed by a way it ends in
the source, on arguments that the target's refine and from a traced state
that the target's refines, when the places of a call are monotone in the
traced layer and the callee's runs of ops are, on arguments and from traced
states that refine others. -/
theorem Func.traceTail_allowed (hm : HooksTraceMonotone B (TraceState Mem unit) d) {M : Module d}
    {n : Nat} {g : Func d} {args args' : List (DVal d)} {body : List (Operation d)}
    {s s' : TraceState Mem unit} (hargs : args ⊑ args') (hS : s ⊑ s')
    (h : ∀ (a a' : List (DVal d)) (u u' : TraceState Mem unit), a ⊑ a' → u ⊑ u' → ∀ e',
      Func.traceOps B M n g (g.bindParams a') body u' e' → TraceEnd.NotStuck e' →
      ∃ e, Func.traceOps B M n g (g.bindParams a) body u e ∧ TraceEnd.Allows Result.InStep e e')
    {e' : TraceEnd B (TraceState Mem unit) (Except Stuck (Result (List (DVal d) × Nat)))}
    (hx : Func.traceTail B M n g args' body s' e') (hne : TraceEnd.NotStuck e') :
    ∃ e, Func.traceTail B M n g args body s e ∧ TraceEnd.Allows Result.InStep e e' := by
  rcases Func.traceTail_iff.1 hx with ⟨r, t, he', rfl⟩ | ⟨a', t₁', s₁', e₁', he', hr', rfl⟩
  · obtain ⟨e₁, he, hle⟩ := hm.enterArgs g.paramAttrsAll hargs _ _
      (TraceState.IsRefinedBy.enter (TraceState.IsRefinedBy.exit hS)) _ he'
    rcases e₁ with ⟨r₁, t₁⟩ | ⟨_, _, _⟩
    · exact ⟨_, Func.traceTail_iff.2 (.inl ⟨r₁, t₁, he, rfl⟩), hle⟩
    · exact hle.elim
  · obtain ⟨e₁, he, hle⟩ := hm.enterArgs g.paramAttrsAll hargs _ _
      (TraceState.IsRefinedBy.enter (TraceState.IsRefinedBy.exit hS)) _ he'
    rcases e₁ with ⟨r₁, t₁⟩ | ⟨a, t₁, s₁⟩
    · exact ⟨_, Func.traceTail_iff.2 (.inl ⟨r₁, t₁, he, rfl⟩), TraceEnd.Allows.ub_prefix hle _⟩
    obtain ⟨ha, ht₁, hs₁⟩ := hle
    obtain ⟨e₂, hr, hle₂⟩ := h a a' s₁ s₁' ha hs₁ _ hr' hne.of_after
    exact ⟨_, Func.traceTail_iff.2 (.inr ⟨a, t₁, s₁, e₂, he, hr, rfl⟩),
      TraceEnd.Allows.after ht₁ hle₂⟩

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
