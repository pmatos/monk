import Koan.Execution.TraceObligations
import Koan.Execution.CallDefaultsAt

/-!
# Places of a call, monotone in the traced layer

What a call does at the places of its callee's signature (#53) is monotone
in the traced layer (`HooksTraceMonotone`) when, from traced states that
refine others, the slot of a result is one it may be from the others, and
on a value that refines another, what a callee receives as an argument, and
what a call gives as a result with a slot, refine what they are on the
other, with the same slot: each way the hook may end is allowed by a way
it may end from the others, after acts that its own refine. It is the
traced form of `HooksStateMonotone`. The default hooks are monotone
(`HooksTraceMonotone.of_default`), and so are the places of a whole
signature when each is (`HooksTraceMonotone.resultSlots`,
`HooksTraceMonotone.enterArgs`, `HooksTraceMonotone.leaveResults`).
The theorems that compare a call in two traced runs take it. A black box
compares traced states once the callee's frame is left, and only with the
default hooks at the places of its callee (#293), so what a call gives as
results is monotone so compared too, at places that do the default there
(`HooksLeaveExit`, `HooksTraceMonotone.leaveExit`).
-/

namespace Koan

variable {A σ α β γ δ : Type} [HRefinement A A] [HRefinement σ σ]

/-- `pure` refines `pure` on values that are related. -/
theorem TraceRefinedBy.pure {r : α → β → Prop} {a : α} {b : β} (h : r a b) :
    TraceRefinedBy (A := A) (σ := σ) r (Pure.pure a) (Pure.pure b) := by
  intro s s' hS e' he'
  have he' : e' = .ok (b, [], s') := he'
  subst he'
  exact ⟨.ok (a, [], s), rfl, h, trivial, hS⟩

/-- A sequence refines a sequence when its first computation refines the
other's and each continuation on related values does. -/
theorem TraceRefinedBy.bind {r : α → β → Prop} {r' : γ → δ → Prop} {c : TraceM A σ α}
    {c' : TraceM A σ β} {f : α → TraceM A σ γ} {f' : β → TraceM A σ δ}
    (hc : TraceRefinedBy r c c') (hf : ∀ a b, r a b → TraceRefinedBy r' (f a) (f' b)) :
    TraceRefinedBy r' (c >>= f) (c' >>= f') := by
  intro s s' hS e' he'
  rcases (TraceM.bind_apply _ _ _ _).1 he' with ⟨b, t', s₁', e₁', h₁', h₂', rfl⟩ |
    ⟨r₁, t', h₁', rfl⟩
  · obtain ⟨e₀, h₀, hle⟩ := hc s s' hS _ h₁'
    rcases e₀ with ⟨r₀, t₀⟩ | ⟨a, t, s₁⟩
    · refine ⟨_, (TraceM.bind_apply _ _ _ _).2 (.inr ⟨r₀, t₀, h₀, rfl⟩), ?_⟩
      show List.IsRefinedPrefix t₀ (e₁'.after t').trace
      rw [TraceEnd.trace_after]
      exact List.IsRefinedPrefix.append_right hle _
    · obtain ⟨hab, ht, hs₁⟩ := hle
      obtain ⟨e₁, h₁, hle₁⟩ := hf a b hab s₁ s₁' hs₁ _ h₂'
      exact ⟨_, (TraceM.bind_apply _ _ _ _).2 (.inl ⟨a, t, s₁, e₁, h₀, h₁, rfl⟩),
        TraceEnd.Allows.after ht hle₁⟩
  · obtain ⟨e₀, h₀, hle⟩ := hc s s' hS _ h₁'
    rcases e₀ with ⟨r₀, t₀⟩ | ⟨_, _, _⟩
    · exact ⟨_, (TraceM.bind_apply _ _ _ _).2 (.inr ⟨r₀, t₀, h₀, rfl⟩), hle⟩
    · exact hle.elim

variable {d : Dialect} [TyDenote d.Ty] [DialectSignature d] [TyRefinement d.Ty]

variable (A σ d) in
/-- What a call does at the places of a signature (#53) is monotone in the
traced layer: from traced states that refine others, the slot of a result
is a slot it may be from the others; and on a value that refines another,
what a callee receives as an argument, and what a call gives as a result
with a slot, refine what they are on the other, with the same slot. -/
structure HooksTraceMonotone [DialectDenote d (TraceM A σ)] : Prop where
  resultSlot : ∀ (as : List Attr) (t : d.Ty), TraceRefinedBy Eq
    (DialectDenote.resultSlot (m := TraceM A σ) as t) (DialectDenote.resultSlot (m := TraceM A σ) as t)
  enterArg : ∀ (as : List Attr) (t : d.Ty) (x x' : toType t), TyRefinement.IsRefinedBy x x' →
    TraceRefinedBy TyRefinement.IsRefinedBy (DialectDenote.enterArg (m := TraceM A σ) as t x)
      (DialectDenote.enterArg (m := TraceM A σ) as t x')
  leaveResult : ∀ (as : List Attr) (t : d.Ty) (slot : Option (toType t)) (x x' : toType t),
    TyRefinement.IsRefinedBy x x' →
    TraceRefinedBy TyRefinement.IsRefinedBy (DialectDenote.leaveResult (m := TraceM A σ) as t slot x)
      (DialectDenote.leaveResult (m := TraceM A σ) as t slot x')

namespace HooksTraceMonotone

/-- The default hooks are monotone in the traced layer. -/
theorem of_default [DialectDenote d (TraceM A σ)] (h : HooksDefault d (TraceM A σ)) :
    HooksTraceMonotone A σ d where
  resultSlot as t := by rw [h.resultSlot]; exact TraceRefinedBy.pure rfl
  enterArg as t x x' hx := by rw [h.enterArg, h.enterArg]; exact TraceRefinedBy.pure hx
  leaveResult as t s x x' hx := by rw [h.leaveResult, h.leaveResult]; exact TraceRefinedBy.pure hx

variable [DialectDenote d (TraceM A σ)] (hm : HooksTraceMonotone A σ d)
include hm

/-- From traced states that refine others, the slots a call makes are slots
it may make from the others. -/
theorem resultSlots : ∀ (ass : List (List Attr)) (ts : List d.Ty),
    TraceRefinedBy Eq (Koan.resultSlots (m := TraceM A σ) ass ts)
      (Koan.resultSlots (m := TraceM A σ) ass ts)
  | as :: ass, t :: ts => by
    simp only [Koan.resultSlots]
    exact TraceRefinedBy.bind (hm.resultSlot as t) fun _ _ ho => ho ▸
      TraceRefinedBy.bind (resultSlots ass ts) fun _ _ hos => hos ▸ TraceRefinedBy.pure rfl
  | [], _ => TraceRefinedBy.pure rfl
  | _ :: _, [] => TraceRefinedBy.pure rfl

/-- Giving a callee arguments that refine others refines giving it those
others. -/
theorem enterArgs : ∀ (ass : List (List Attr)) {vs vs' : List (DVal d)}, vs ⊑ vs' →
    TraceRefinedBy (· ⊑ ·) (Koan.enterArgs (m := TraceM A σ) ass vs)
      (Koan.enterArgs (m := TraceM A σ) ass vs')
  | [], _, _, h => TraceRefinedBy.pure h
  | _ :: _, [], [], _ => TraceRefinedBy.pure trivial
  | as :: ass, ⟨t, x⟩ :: vs, ⟨t', x'⟩ :: vs', ⟨⟨htt, hx⟩, hvs⟩ => by
    cases htt
    simp only [Koan.enterArgs]
    exact TraceRefinedBy.bind (hm.enterArg as t x x' hx) fun _ _ hy =>
      TraceRefinedBy.bind (enterArgs ass hvs) fun _ _ hys => TraceRefinedBy.pure ⟨⟨rfl, hy⟩, hys⟩
  | _ :: _, [], _ :: _, h | _ :: _, _ :: _, [], h => h.elim

/-- Giving a call results that refine others, with the same slots, refines
giving it those others. -/
theorem leaveResults [DecidableEq d.Ty] : ∀ (ass : List (List Attr)) (slots : List (Option (DVal d)))
    {vs vs' : List (DVal d)}, vs ⊑ vs' →
    TraceRefinedBy (· ⊑ ·) (Koan.leaveResults (m := TraceM A σ) ass slots vs)
      (Koan.leaveResults (m := TraceM A σ) ass slots vs')
  | [], _, _, _, h => TraceRefinedBy.pure h
  | _ :: _, _, [], [], _ => TraceRefinedBy.pure trivial
  | as :: ass, slots, ⟨t, x⟩ :: vs, ⟨t', x'⟩ :: vs', ⟨⟨htt, hx⟩, hvs⟩ => by
    cases htt
    simp only [Koan.leaveResults]
    exact TraceRefinedBy.bind (hm.leaveResult as t _ x x' hx) fun _ _ hy =>
      TraceRefinedBy.bind (leaveResults ass slots.tail hvs) fun _ _ hys =>
        TraceRefinedBy.pure ⟨⟨rfl, hy⟩, hys⟩
  | _ :: _, _, [], _ :: _, h | _ :: _, _, _ :: _, [], h => h.elim

end HooksTraceMonotone

section

variable {A : Type} [HRefinement A A] {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem]
  {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d]
  [DialectDenote d (TraceM (Step A) (TraceState Mem unit))] [TyRefinement d.Ty]

/-- Traced states that refine others, or, when `Q` holds, whose frames,
left, refine the others'. A black box speaks of a traced state only once
the frame is left (#293), and only with the default hooks, which `Q` then
says (`TAllowedExit`). -/
def TraceState.ExitRefined (Q : Prop) (s s' : TraceState Mem unit) : Prop :=
  s ⊑ s' ∨ Q ∧ ({ s with mem := s.mem.exit } : TraceState Mem unit) ⊑ { s' with mem := s'.mem.exit }

/-- Traced states compared once the frame is left, or that refine others,
refine those others once the frame is left. -/
theorem TraceState.ExitRefined.exit {Q : Prop} {s s' : TraceState Mem unit}
    (h : s.ExitRefined Q s') :
    ({ s with mem := s.mem.exit } : TraceState Mem unit) ⊑ { s' with mem := s'.mem.exit } :=
  h.elim TraceState.IsRefinedBy.exit (·.2)

/-- Ways of ending that allow others still do with their frames left. -/
theorem TraceEnd.Allows.exit {α β : Type} {r : α → β → Prop}
    {e : TraceEnd (Step A) (TraceState Mem unit) α} {e' : TraceEnd (Step A) (TraceState Mem unit) β}
    (h : TraceEnd.Allows r e e') :
    TraceEnd.Allows r
      (e.map fun p => (p.1, p.2.1, ({ p.2.2 with mem := p.2.2.mem.exit } : TraceState Mem unit)))
      (e'.map fun p => (p.1, p.2.1, ({ p.2.2 with mem := p.2.2.mem.exit } : TraceState Mem unit))) := by
  rcases e with ⟨_, _⟩ | ⟨_, _, _⟩ <;> rcases e' with ⟨_, _⟩ | ⟨_, _, _⟩
  · exact h
  · exact h
  · exact h.elim
  · exact ⟨h.1, h.2.1, TraceState.IsRefinedBy.exit h.2.2⟩

variable (A Mem unit d) in
/-- What a call gives as its results at the places whose attributes are
`ass`, given their slots, is monotone from traced states compared once the
innermost frame is left: on results that refine others, from traced states
that refine the others', or, when `Q` holds, whose frames, left, refine the
others', each way it may end is allowed by a way it may end on those
others, with the traced states compared once the frame is left. Monotone
places give it when `Q` makes the places do the default
(`HooksTraceMonotone.leaveExit`): with hooks that copy a result out of the
callee's frame, as an `sret` result is (#53), it needs the frame's units,
which a black box's frame, left, no longer shows. -/
def HooksLeaveExit (Q : Prop) (ass : List (List Attr)) : Prop :=
  ∀ (slots : List (Option (DVal d))) {vs vs' : List (DVal d)}, vs ⊑ vs' →
    ∀ s s' : TraceState Mem unit, s.ExitRefined Q s' →
      ∀ e', leaveResults (m := TraceM (Step A) (TraceState Mem unit)) ass slots vs' s' e' →
        ∃ e, leaveResults (m := TraceM (Step A) (TraceState Mem unit)) ass slots vs s e ∧
          TraceEnd.Allows (· ⊑ ·)
            (e.map fun p => (p.1, p.2.1, ({ p.2.2 with mem := p.2.2.mem.exit } : TraceState Mem unit)))
            (e'.map fun p => (p.1, p.2.1, ({ p.2.2 with mem := p.2.2.mem.exit } : TraceState Mem unit)))

/-- Monotone places give a call's results monotone once the frame is left:
from traced states that refine others by their monotonicity, and, when `Q`
makes the places do the default, as they are. -/
theorem HooksTraceMonotone.leaveExit [LawfulMonad (TraceM (Step A) (TraceState Mem unit))]
    (hm : HooksTraceMonotone (Step A) (TraceState Mem unit) d) {Q : Prop} {ass : List (List Attr)}
    (hQ : Q → ∀ as ∈ ass, ∀ t sl x,
      DialectDenote.leaveResult (d := d) (m := TraceM (Step A) (TraceState Mem unit)) as t sl x =
        pure x) :
    HooksLeaveExit A Mem unit d Q ass := by
  intro slots vs vs' hvs s s' hS e' he'
  rcases hS with hS | ⟨h, hS⟩
  · obtain ⟨e, he, hle⟩ := hm.leaveResults ass slots hvs s s' hS e' he'
    exact ⟨e, he, hle.exit⟩
  · rw [leaveResults_eq_at ass (hQ h)] at he' ⊢
    have he' : e' = .ok (vs', [], s') := he'
    subst he'
    exact ⟨.ok (vs, [], s), rfl, hvs, trivial, hS⟩

end

end Koan
