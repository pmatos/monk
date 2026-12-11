import Koan.Execution.TraceMoveCases
import Koan.Execution.TraceBlackBox

/-!
# Finitely many callees

When every rule that picks a callee (#48) has finitely many outcomes, given
the world's answers, an op calls finitely many symbols on finitely many
arguments, by a call (`Func.TCallsAt.finite`) or a tail call
(`Func.TTailsAt.finite`), after finitely many outcomes of its rule.
`Koan.Execution.TraceMoveFinite` counts the moves of a configuration on
these.
-/

namespace Koan

open Memory

variable {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem]
  {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  {M : Module d}

variable {E Ans : Type} [DialectDenote d (TraceM (Step (Act E Ans)) (TraceState Mem unit))]
  [DialectExtCall d (TraceM (Step (Act E Ans)) (TraceState Mem unit))]

omit [DecidableEq Mem] in
/-- An op calls, on its operands and from a traced state, finitely many
symbols on finitely many arguments, after finitely many steps and acts that
agree with an answer stream, from finitely many traced states: one callee
when it names it, and one for each outcome of the rule that picks it
otherwise, which has finitely many. -/
theorem Func.TCallsAt.finite (hfin : OpsStepFinite d E Ans (TraceState Mem unit))
    (o : Operation d) (args : HVector toType (sig o.op)) (s : TraceState Mem unit)
    (ans : Nat → Option Ans) :
    ∃ L : List (Nat × List (Step (Act E Ans)) × TraceState Mem unit × Name × List (DVal d)),
      ∀ δ sym ts (cargs : HVector toType ts) t₀ s₁,
        Func.TCallsAt M o args s δ sym ts cargs 0 t₀ s₁ → Act.Agrees ans (Step.actsOf t₀) →
        (δ, t₀, s₁, sym, cargs.toDVals) ∈ L := by
  cases hc : callee? o.op with
  | none => exact ⟨[], fun _ _ _ _ _ _ h => by cases h <;> simp_all⟩
  | some c =>
  cases c with
  | fixed sym =>
    refine ⟨[(0, [], s, sym, args.toDVals)], fun δ sym' ts cargs t₀ s₁ h _ => ?_⟩
    cases h with
    | fixed hc' => rw [hc'] at hc; cases hc; exact List.mem_singleton_self _
    | picked hc' => rw [hc'] at hc; cases hc
  | picked =>
    obtain ⟨L, hL⟩ := hfin.2.2 o.op hc (M.callable (sig o.op).tail (returnTypes o.op)) args s ans
    refine ⟨L.map fun p => (1, p.2.1, p.2.2, p.1, args.tail.toDVals),
      fun δ sym ts cargs t₀ s₁ h hag => ?_⟩
    cases h with
    | fixed hc' => rw [hc'] at hc; cases hc
    | picked _ hs => exact List.mem_map.2 ⟨_, hL _ _ _ hs hag, rfl⟩

omit [DecidableEq Mem] in
/-- Acts that agree with a stream, the first of them a call's, are the call's
acts agreeing with it, then the rest agreeing with it after them. -/
theorem Act.agrees_actsOf_append {ans : Nat → Option Ans} {t₀ t : List (Step (Act E Ans))}
    (h : Act.Agrees ans (Step.actsOf (t₀ ++ t))) :
    Act.Agrees ans (Step.actsOf t₀) ∧
      Act.Agrees (fun i => ans ((Step.actsOf t₀).length + i)) (Step.actsOf t) := by
  rw [Step.actsOf_append] at h
  exact Act.agrees_append.1 h

omit [DecidableEq Mem] in
/-- A tail call calls, on its op's operands and from a traced state,
finitely many symbols on finitely many arguments, after finitely many steps
and acts that agree with an answer stream, from finitely many traced
states: one callee when its op names it, and one for each outcome of the
rule that picks it otherwise, which has finitely many. -/
theorem Func.TTailsAt.finite {f : Func d} (hfin : OpsStepFinite d E Ans (TraceState Mem unit))
    (o : Operation d) (args : HVector toType (sig o.op)) (s : TraceState Mem unit)
    (ans : Nat → Option Ans) :
    ∃ L : List (Nat × List (Step (Act E Ans)) × TraceState Mem unit × Name × List (DVal d)),
      ∀ δ sym ts (cargs : HVector toType ts) t₀ s₁,
        Func.TTailsAt M f o args s δ sym ts cargs 0 t₀ s₁ → Act.Agrees ans (Step.actsOf t₀) →
        (δ, t₀, s₁, sym, cargs.toDVals) ∈ L := by
  cases hc : callee? o.op with
  | none => exact ⟨[], fun _ _ _ _ _ _ h => by cases h <;> simp_all⟩
  | some c =>
  cases c with
  | fixed sym =>
    refine ⟨[(0, [], s, sym, args.toDVals)], fun δ sym' ts cargs t₀ s₁ h _ => ?_⟩
    cases h with
    | fixed hc' => rw [hc'] at hc; cases hc; exact List.mem_singleton_self _
    | picked hc' => rw [hc'] at hc; cases hc
  | picked =>
    obtain ⟨L, hL⟩ := hfin.2.2 o.op hc (M.tailCallable (sig o.op).tail f.results f.resultAttrsAll) args s ans
    refine ⟨L.map fun p => (1, p.2.1, p.2.2, p.1, args.tail.toDVals),
      fun δ sym ts cargs t₀ s₁ h hag => ?_⟩
    cases h with
    | fixed hc' => rw [hc'] at hc; cases hc
    | picked _ hs => exact List.mem_map.2 ⟨_, hL _ _ _ hs hag, rfl⟩

end Koan
