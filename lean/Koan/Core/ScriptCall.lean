import Koan.Core.ExtCallRule

/-!
# One external response

The executable resolves the supplied reply against the same escaped
allocations and memory actions as the traced declaration rule.
-/

namespace Koan.Core

variable {N : Type} [DecidableEq N] {w : N → Nat} (μ : Nat → N)

/-- The result of answering one external call with a particular reply and
list of actions. A pointer in the reply may name an allocation created by
those actions. -/
def answerCall (g : Name) (args : List (DVal CoreDialect)) (rs : List Ty)
    (reply : Reply) (actions : List WorldAct) (s : TraceState N w) :
    Option (List (DVal CoreDialect) × Act Event (Reply × List WorldAct) × TraceState N w) := do
  let before := s.escapeCall μ (HasPtrs.ptrs args)
  let after ← WorldAct.applyAll μ actions before
  let values ← readReply μ after rs reply
  pure (values, ⟨Event.ofCall μ before g args, (reply, actions)⟩, after)

/-- The executable response produces precisely the paths of the traced
external-call rule, indexed by the answer the world gave. -/
theorem traceExtCall_iff_answerCall {g : Name} {args : List (DVal CoreDialect)} {rs : List Ty}
    {s : TraceState N w} {e : TraceEnd (Act Event (Reply × List WorldAct)) (TraceState N w) _} :
    traceExtCall μ g args rs s e ↔ ∃ reply actions vs a s',
      answerCall μ g args rs reply actions s = some (vs, a, s') ∧ e = .ok (vs, [a], s') := by
  rw [traceExtCall_iff]
  constructor
  · rintro ⟨reply, acts, after, vs, ha, hr, rfl⟩
    exact ⟨reply, acts, vs, _, after, by simp [answerCall, ha, hr], rfl⟩
  · rintro ⟨reply, acts, vs, a, after, h, rfl⟩
    simp only [answerCall, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨s', hact, vs', hr, h⟩ := h
    cases h
    exact ⟨reply, acts, _, _, hact, hr, rfl⟩

/-- Successful execution records the supplied answer unchanged, and the reply
has exactly the declared result types. -/
theorem answerCall_reply {g : Name} {args : List (DVal CoreDialect)} {rs : List Ty}
    {reply : Reply} {actions : List WorldAct} {s after : TraceState N w} {vs a}
    (h : answerCall μ g args rs reply actions s = some (vs, a, after)) :
    a.answer = (reply, actions) ∧ reply.map (·.1) = rs := by
  simp only [answerCall, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, hr, h⟩ := h
  cases h
  refine ⟨rfl, ?_⟩
  unfold readReply at hr
  split at hr
  · rename_i h
    exact h.1
  · cases hr

end Koan.Core
