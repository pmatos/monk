import Koan.Execution.TraceEnters
import Koan.Execution.TraceHooksMonotone
import Koan.Execution.EnvRefine

/-!
# An entry allowed by an entry

When what a call does at the places of a signature is monotone in the
traced layer (`HooksTraceMonotone`), a call's entry on arguments and from a
traced state that refine others is allowed by its entry on those others: by
UB of the call, after acts that the entry's first refine, or by an entry
whose acts, traced state and callee's environment the entry's refine
(`Func.TEnters.allowed`). So for a tail call's (`Func.TTailEnters.allowed`).
-/

namespace Koan

open Memory

variable {B : Type} [HRefinement B B] {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem]
  {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [TyRefinement d.Ty]
  [DialectDenote d (TraceM B (TraceState Mem unit))]
  [DialectExtCall d (TraceM B (TraceState Mem unit))]
  {M : Module d} {g : Func d} {args args' : List (DVal d)} {s s' : TraceState Mem unit}

/-- A call's entry on arguments and from a traced state that refine others
is allowed by its entry on those others: by UB of the call, at every budget
and on every entry block, after acts that the entry's first refine; or by an
entry whose acts, traced state and callee's environment the entry's
refine. -/
theorem Func.TEnters.allowed (hm : HooksTraceMonotone B (TraceState Mem unit) d)
    (ha : args ⊑ args') (hs : s ⊑ s') {t' : List B} {s₁' : TraceState Mem unit} {env' : Env d}
    (hE' : Func.TEnters B g args' s' t' s₁' env') :
    (∃ r t, (∀ n body, Func.traceCall B M n g args body s (.error (r, t))) ∧
      List.IsRefinedPrefix t t') ∨
    ∃ t s₁ env, Func.TEnters B g args s t s₁ env ∧ t ⊑ t' ∧ s₁ ⊑ s₁' ∧ env.IsRefinedBy env' := by
  obtain ⟨slots', t₁', s₂', args₁', t₂', hs', he', rfl, rfl⟩ := hE'
  obtain ⟨e₁, hs₁, hal₁⟩ := hm.resultSlots _ _ s s' hs _ hs'
  rcases e₁ with ⟨r, t₁⟩ | ⟨slots, t₁, s₂⟩
  · exact .inl ⟨r, t₁, fun n body => Func.traceCall_iff.2 (.slotUB hs₁), hal₁.append_right _⟩
  obtain ⟨rfl, ht₁, hs₂⟩ := hal₁
  obtain ⟨e₂, he₂, hal₂⟩ := hm.enterArgs _ ha _ _ (TraceState.IsRefinedBy.enter hs₂) _ he'
  rcases e₂ with ⟨r, t₂⟩ | ⟨args₁, t₂, s₃⟩
  · exact .inl ⟨r, t₁ ++ t₂, fun n body => Func.traceCall_iff.2 (.enterUB hs₁ he₂),
      List.IsRefinedPrefix.append_left ht₁ hal₂⟩
  obtain ⟨hargs₁, ht₂, hs₃⟩ := hal₂
  exact .inr ⟨_, _, _, ⟨slots, t₁, s₂, args₁, t₂, hs₁, he₂, rfl, rfl⟩,
    List.IsRefinedBy.append ht₁ ht₂, hs₃, Env.isRefinedBy_bindParams g hargs₁⟩

/-- A tail call's entry on arguments and from a traced state that refine
others is allowed by its entry on those others: by UB of the tail call, at
every budget and on every entry block, after acts that the entry's first
refine; or by an entry whose acts, traced state and callee's environment
the entry's refine. -/
theorem Func.TTailEnters.allowed (hm : HooksTraceMonotone B (TraceState Mem unit) d)
    (ha : args ⊑ args') (hs : s ⊑ s') {t' : List B} {s₁' : TraceState Mem unit} {env' : Env d}
    (hE' : Func.TTailEnters B g args' s' t' s₁' env') :
    (∃ r t, (∀ n body, Func.traceTail B M n g args body s (.error (r, t))) ∧
      List.IsRefinedPrefix t t') ∨
    ∃ t s₁ env, Func.TTailEnters B g args s t s₁ env ∧ t ⊑ t' ∧ s₁ ⊑ s₁' ∧
      env.IsRefinedBy env' := by
  obtain ⟨args₁', he', rfl⟩ := hE'
  obtain ⟨e, he, hal⟩ := hm.enterArgs _ ha _ _
    (TraceState.IsRefinedBy.enter (TraceState.IsRefinedBy.exit hs)) _ he'
  rcases e with ⟨r, t⟩ | ⟨args₁, t, s₁⟩
  · exact .inl ⟨r, t, fun n body => Func.traceTail_iff.2 (.inl ⟨r, t, he, rfl⟩), hal⟩
  obtain ⟨hargs₁, ht, hs₁⟩ := hal
  exact .inr ⟨_, _, _, ⟨args₁, he, rfl⟩, ht, hs₁, Env.isRefinedBy_bindParams g hargs₁⟩

end Koan
