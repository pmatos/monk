import Koan.Execution.TraceEnters
import Koan.Execution.TraceCallsFinite

/-!
# Finitely many entries of a call

When what a call does at each place of a signature has finitely many
outcomes, given the world's answers (`HooksStepFinite`), a call of a
function on given arguments, from a traced state, enters it in finitely
many ways whose acts agree with an answer stream (`Func.TEnters.finite`),
and so does a tail call (`Func.TTailEnters.finite`) and the frame of a call
that the world answers (`frameEnters_finite`).
-/

namespace Koan

open Memory

variable {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem]
  {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d]
  {E Ans : Type} [DialectDenote d (TraceM (Step (Act E Ans)) (TraceState Mem unit))]

omit [DecidableEq Mem] in
/-- The outcomes of a hook with finitely many, from a traced state, whose
acts agree with an answer stream, are in a list. -/
theorem ExceptStepFinite.lift_cover {α : Type} {x : TraceM (Step (Act E Ans)) (TraceState Mem unit) α}
    (h : ExceptStepFinite (ExceptT.lift x : ExceptT Stuck _ α)) (s : TraceState Mem unit)
    (ans : Nat → Option Ans) :
    ∃ L : List (α × List (Step (Act E Ans)) × TraceState Mem unit),
      ∀ a t s', x s (.ok (a, t, s')) → Act.Agrees ans (Step.actsOf t) → (a, t, s') ∈ L := by
  obtain ⟨L, hL⟩ := h s ans
  exact ⟨L, fun a t s' hx hag => hL _ _ _ ((TraceM.run_lift _ _ _).2 (.inl ⟨_, _, _, hx, rfl⟩)) hag⟩

omit [DecidableEq Mem] [DecidableEq d.Ty] in
/-- A call of `g` on `args`, from a traced state, enters it in finitely many
ways whose acts agree with an answer stream, when its hooks have finitely
many outcomes. -/
theorem Func.TEnters.finite (hooks : HooksStepFinite d E Ans (TraceState Mem unit)) (g : Func d)
    (args : List (DVal d)) (s : TraceState Mem unit) (ans : Nat → Option Ans) :
    ∃ L : List (List (Step (Act E Ans)) × TraceState Mem unit × Env d),
      ∀ t s' env, Func.TEnters (Step (Act E Ans)) g args s t s' env →
        Act.Agrees ans (Step.actsOf t) → (t, s', env) ∈ L := by
  have hR := ExceptStepFinite.bindRelation (E := E) (Ans := Ans) (σ := TraceState Mem unit)
  obtain ⟨L₁, h₁⟩ := ExceptStepFinite.lift_cover (hooks.resultSlots hR g.resultAttrsAll g.results)
    s ans
  obtain ⟨C, hC⟩ := List.exists_cover (L := L₁)
    (P := fun (p : List (Option (DVal d)) × List (Step (Act E Ans)) × TraceState Mem unit)
      (q : List (DVal d) × List (Step (Act E Ans)) × TraceState Mem unit) =>
      enterArgs (m := TraceM (Step (Act E Ans)) (TraceState Mem unit)) g.paramAttrsAll args
        { p.2.2 with mem := p.2.2.mem.enter } (.ok (q.1, q.2.1, q.2.2)) ∧
      Act.Agrees (fun i => ans ((Step.actsOf p.2.1).length + i)) (Step.actsOf q.2.1))
    fun p _ => by
      obtain ⟨C, hC⟩ := ExceptStepFinite.lift_cover (hooks.enterArgs hR g.paramAttrsAll args)
        { p.2.2 with mem := p.2.2.mem.enter } fun i => ans ((Step.actsOf p.2.1).length + i)
      exact ⟨C, fun q hq => hC _ _ _ hq.1 hq.2⟩
  refine ⟨L₁.flatMap fun p => C.map fun q => (p.2.1 ++ q.2.1, q.2.2, g.bindParams q.1),
    fun t s' env ⟨slots, t₁, s₁, args', t₂, hs, he, henv, ht⟩ hag => ?_⟩
  subst henv ht
  obtain ⟨hag₁, hag₂⟩ := Act.agrees_actsOf_append hag
  have hp := h₁ _ _ _ hs hag₁
  exact List.mem_flatMap.2 ⟨_, hp, List.mem_map.2 ⟨(args', t₂, s'), hC _ hp _ ⟨he, hag₂⟩, rfl⟩⟩

omit [DecidableEq d.Ty] in
/-- A tail call of `g` on `args`, from a traced state, enters it in finitely
many ways whose acts agree with an answer stream, when its hooks have
finitely many outcomes. -/
theorem Func.TTailEnters.finite (hooks : HooksStepFinite d E Ans (TraceState Mem unit))
    (g : Func d) (args : List (DVal d)) (s : TraceState Mem unit) (ans : Nat → Option Ans) :
    ∃ L : List (List (Step (Act E Ans)) × TraceState Mem unit × Env d),
      ∀ t s' env, Func.TTailEnters (Step (Act E Ans)) g args s t s' env →
        Act.Agrees ans (Step.actsOf t) → (t, s', env) ∈ L := by
  have hR := ExceptStepFinite.bindRelation (E := E) (Ans := Ans) (σ := TraceState Mem unit)
  obtain ⟨L, hL⟩ := ExceptStepFinite.lift_cover (hooks.enterArgs hR g.paramAttrsAll args)
    { s with mem := s.mem.exit.enter } ans
  refine ⟨L.map fun q => (q.2.1, q.2.2, g.bindParams q.1),
    fun t s' env ⟨args', he, henv⟩ hag => ?_⟩
  subst henv
  exact List.mem_map.2 ⟨_, hL _ _ _ he hag, rfl⟩

omit [DecidableEq Mem] [DecidableEq d.Ty] in
/-- The frame of a call that the world answers, its result slots and its
entered arguments, has finitely many outcomes from a traced state whose acts
agree with an answer stream, when its hooks have. -/
theorem frameEnters_finite (hooks : HooksStepFinite d E Ans (TraceState Mem unit))
    (as : List (List Attr)) (rs : List d.Ty) (ps : List (List Attr)) (args : List (DVal d))
    (s : TraceState Mem unit) (ans : Nat → Option Ans) :
    ∃ L : List (List (Option (DVal d)) × List (DVal d) × List (Step (Act E Ans)) × TraceState Mem unit),
      ∀ slots t₁ s₁ args' t₂ s₂,
        resultSlots (m := TraceM (Step (Act E Ans)) (TraceState Mem unit)) as rs s (.ok (slots, t₁, s₁)) →
        enterArgs (m := TraceM (Step (Act E Ans)) (TraceState Mem unit)) ps args
          { s₁ with mem := s₁.mem.enter } (.ok (args', t₂, s₂)) →
        Act.Agrees ans (Step.actsOf (t₁ ++ t₂)) → (slots, args', t₁ ++ t₂, s₂) ∈ L := by
  have hR := ExceptStepFinite.bindRelation (E := E) (Ans := Ans) (σ := TraceState Mem unit)
  obtain ⟨L₁, h₁⟩ := ExceptStepFinite.lift_cover (hooks.resultSlots hR as rs) s ans
  obtain ⟨C, hC⟩ := List.exists_cover (L := L₁)
    (P := fun (p : List (Option (DVal d)) × List (Step (Act E Ans)) × TraceState Mem unit)
      (q : List (DVal d) × List (Step (Act E Ans)) × TraceState Mem unit) =>
      enterArgs (m := TraceM (Step (Act E Ans)) (TraceState Mem unit)) ps args
        { p.2.2 with mem := p.2.2.mem.enter } (.ok (q.1, q.2.1, q.2.2)) ∧
      Act.Agrees (fun i => ans ((Step.actsOf p.2.1).length + i)) (Step.actsOf q.2.1))
    fun p _ => by
      obtain ⟨C, hC⟩ := ExceptStepFinite.lift_cover (hooks.enterArgs hR ps args)
        { p.2.2 with mem := p.2.2.mem.enter } fun i => ans ((Step.actsOf p.2.1).length + i)
      exact ⟨C, fun q hq => hC _ _ _ hq.1 hq.2⟩
  refine ⟨L₁.flatMap fun p => C.map fun q => (p.1, q.1, p.2.1 ++ q.2.1, q.2.2),
    fun slots t₁ s₁ args' t₂ s₂ hs he hag => ?_⟩
  obtain ⟨hag₁, hag₂⟩ := Act.agrees_actsOf_append hag
  have hp := h₁ _ _ _ hs hag₁
  exact List.mem_flatMap.2 ⟨_, hp, List.mem_map.2 ⟨(args', t₂, s₂), hC _ hp _ ⟨he, hag₂⟩, rfl⟩⟩

end Koan
