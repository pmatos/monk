import Koan.Execution.CallbackFinite
import Koan.Execution.CallbackFirst
import Koan.Execution.TraceCallsFinite

/-!
# Finitely many calls of a callback run

`Listed` is the property that one list holds every value of a predicate.
Given the world's answers, an op calls finitely many symbols on finitely many
arguments (`listed_calls`), and so does a tail call (`listed_tails`) and the
world's response to a declaration (`listed_callbacks`); an entered function
has finitely many outcomes at one budget (`enter_finite`), when ops, rules
that pick a callee and responses of the world have finitely many outcomes
(`Finite`).
-/

namespace Koan

/-- A list holds every value that meets `P`. -/
def Listed {α : Type} (P : α → Prop) : Prop := ∃ L : List α, ∀ a, P a → a ∈ L

namespace Listed

variable {α β : Type} {P : α → Prop} {Q : β → Prop}

theorem mono {P' : α → Prop} (h : Listed P) (hP : ∀ a, P' a → P a) : Listed P' :=
  h.imp fun _ hL a ha => hL a (hP a ha)

theorem or {P' : α → Prop} (h : Listed P) (h' : Listed P') : Listed fun a => P a ∨ P' a := by
  obtain ⟨L, hL⟩ := h
  obtain ⟨L', hL'⟩ := h'
  exact ⟨L ++ L', fun a ha => List.mem_append.2 (ha.imp (hL a) (hL' a))⟩

/-- At most one value meets `P`. -/
theorem unique (h : ∀ a b, P a → P b → a = b) : Listed P := by
  by_cases hp : ∃ a, P a
  · obtain ⟨a, ha⟩ := hp
    exact ⟨[a], fun b hb => List.mem_singleton.2 (h b a hb ha)⟩
  · exact ⟨[], fun a ha => absurd ⟨a, ha⟩ hp⟩

/-- Listed values, each with a list of those it goes on to. -/
theorem bind {R : α → β → Prop} (h : Listed P) (hR : ∀ a, P a → Listed (R a)) :
    Listed fun b => ∃ a, P a ∧ R a b := by
  obtain ⟨L, hL⟩ := h
  obtain ⟨C, hC⟩ := List.exists_cover (L := L) (P := fun a b => P a ∧ R a b) fun a _ => by
    by_cases ha : P a
    · obtain ⟨C, hC⟩ := hR a ha
      exact ⟨C, fun b hb => hC b hb.2⟩
    · exact ⟨[], fun b hb => absurd hb.1 ha⟩
  exact ⟨C, fun b ⟨a, ha, hb⟩ => hC a (hL a ha) b ⟨ha, hb⟩⟩

theorem map (h : Listed P) (f : α → β) : Listed fun b => ∃ a, P a ∧ b = f a :=
  h.bind fun _ _ => unique fun _ _ h₁ h₂ => h₁.trans h₂.symm

end Listed

namespace CallInteraction

open Memory

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  {E Ans N : Type} [DecidableEq N] {w : N → Nat}
  [DialectDenote d (TraceM (Step (Act E Ans)) (TraceState N w))]
  {respond : Respond d (TraceM (Step (Act E Ans)) (TraceState N w))} {M : Module d}

/-- An entered function has finitely many outcomes at one budget, given the
world's answers. -/
theorem enter_finite (hfin : Finite respond) (n : Nat) (g : Func d) (vs : List (DVal d)) :
    ExceptStepFinite (enter respond M n g vs) :=
  ExceptStepFinite.callWith hfin.hooks fun g env body => runOps_finite respond hfin M n g env body

omit [DecidableEq N] in
/-- An op calls finitely many symbols on finitely many arguments, after
finitely many acts that agree with an answer stream, from finitely many
traced states. -/
theorem listed_calls (hfin : Finite respond) (o : Operation d) (args : HVector toType (sig o.op))
    (s : TraceState N w) (ans : Nat → Option Ans) :
    Listed fun κ : Nat × List (Step (Act E Ans)) × TraceState N w × Name × List d.Ty × List (DVal d) =>
      ∃ ts, ∃ cargs : HVector toType ts, Func.TCallsAt M o args s κ.1 κ.2.2.2.1 ts cargs 0 κ.2.1 κ.2.2.1 ∧
        κ.2.2.2.2 = (ts, cargs.toDVals) ∧ Act.Agrees ans (Step.actsOf κ.2.1) := by
  by_cases hp : callee? o.op = some .picked
  · obtain ⟨L, hL⟩ := hfin.pick o.op (M.callable (sig o.op).tail (returnTypes o.op)) args hp s ans
    refine ⟨L.map fun p => (1, p.2.1, p.2.2, p.1, (sig o.op).tail, args.tail.toDVals), ?_⟩
    rintro ⟨δ, t₀, s₁, sym, _⟩ ⟨ts, cargs, hc, rfl, hag⟩
    cases hc with
    | fixed hf => rw [hp] at hf; cases hf
    | picked _ hs => exact List.mem_map.2 ⟨_, hL _ _ _ hs hag, rfl⟩
  · refine Listed.unique ?_
    rintro ⟨δ, t₀, s₁, sym, _⟩ ⟨δ', t₀', s₁', sym', _⟩ ⟨ts, cargs, hc, rfl, -⟩ ⟨ts', cargs', hc', rfl, -⟩
    cases hc with
    | picked hf => exact absurd hf hp
    | fixed hf =>
      cases hc' with
      | picked hf' => exact absurd hf' hp
      | fixed hf' =>
        rw [hf] at hf'
        cases hf'
        rfl

omit [DecidableEq N] in
/-- And so does a tail call. -/
theorem listed_tails (hfin : Finite respond) (f : Func d) (o : Operation d)
    (args : HVector toType (sig o.op)) (s : TraceState N w) (ans : Nat → Option Ans) :
    Listed fun κ : List (Step (Act E Ans)) × TraceState N w × Name × List (DVal d) =>
      ∃ δ ts, ∃ cargs : HVector toType ts, Func.TTailsAt M f o args s δ κ.2.2.1 ts cargs 0 κ.1 κ.2.1 ∧
        κ.2.2.2 = cargs.toDVals ∧ Act.Agrees ans (Step.actsOf κ.1) := by
  by_cases hp : callee? o.op = some .picked
  · obtain ⟨L, hL⟩ := hfin.pick o.op (M.tailCallable (sig o.op).tail f.results f.resultAttrsAll) args hp s ans
    refine ⟨L.map fun p => (p.2.1, p.2.2, p.1, args.tail.toDVals), ?_⟩
    rintro ⟨t₀, s₁, sym, vs⟩ ⟨δ, ts, cargs, hc, rfl, hag⟩
    cases hc with
    | fixed hf => rw [hp] at hf; cases hf
    | picked _ hs => exact List.mem_map.2 ⟨_, hL _ _ _ hs hag, rfl⟩
  · refine Listed.unique ?_
    rintro ⟨t₀, s₁, sym, vs⟩ ⟨t₀', s₁', sym', vs'⟩ ⟨δ, ts, cargs, hc, rfl, -⟩ ⟨δ', ts', cargs', hc', rfl, -⟩
    cases hc with
    | picked hf => exact absurd hf hp
    | fixed hf =>
      cases hc' with
      | picked hf' => exact absurd hf' hp
      | fixed hf' =>
        rw [hf] at hf'
        cases hf'
        rfl

omit [DecidableEq N] [DecidableEq d.Ty] in
/-- The world's response to a declaration calls back finitely many functions
on finitely many arguments, after finitely many acts that agree with an
answer stream, from finitely many traced states. -/
theorem listed_callbacks (hfin : Finite respond) (name : Name) (ts rs : List d.Ty) (phase : CallBoundary d)
    (s : TraceState N w) (ans : Nat → Option Ans) :
    Listed fun κ : Nat × List (Step (Act E Ans)) × TraceState N w × Func d × List (DVal d) =>
      κ.1 = 0 ∧ respond M name ts rs phase s (.ok (.invoke κ.2.2.2.1 κ.2.2.2.2, κ.2.1, κ.2.2.1)) ∧
        Act.Agrees ans (Step.actsOf κ.2.1) := by
  obtain ⟨L, hL⟩ := hfin.response M name ts rs phase s ans
  refine ⟨L.filterMap fun p => match p.1 with
    | .invoke g vs => some (0, p.2.1, p.2.2, g, vs)
    | .finish _ => none, ?_⟩
  rintro ⟨δ, t, s₁, g, vs⟩ ⟨rfl, hr, hag⟩
  exact List.mem_filterMap.2 ⟨_, hL _ _ _ hr hag, rfl⟩

end CallInteraction

end Koan
