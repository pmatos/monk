import Koan.Core.AsmMemoryLaws

/-!
# Assembly views across a change to an unread memory

Changing units while keeping allocation shapes preserves the liveness checks
used to grant handles. Assembly follows stored pointers only in readable
memories, so both executions discover the same handles in the same order.
-/

namespace Koan.Core

open Memory

variable {N : Type} [DecidableEq N] {w : N → Nat} {x : N}
variable {s t : TraceState N w}

/-- Agreement at the boundary of each action: handles have the same meanings,
and the two memories differ only in the contents of the unread memory. -/
structure AsmViewAgree (x : N) (s t : TraceState N w) : Prop where
  escaped : s.escaped = t.escaped
  memories : s.mem.AgreeOff t.mem x

namespace AsmViewAgree

theorem allocs (h : AsmViewAgree x s t) (y : N) :
    (s.mem.mem y).allocs = (t.mem.mem y).allocs := by
  by_cases eq : y = x
  · subst y; exact h.memories.2.2
  · exact congrArg Memory.allocs (h.memories.2.1 y eq)

theorem live (h : AsmViewAgree x s t) (y : N) (a : AllocId) :
    ((s.mem.mem y).blocks[a]?).map (·.live) = ((t.mem.mem y).blocks[a]?).map (·.live) := by
  have shape := Memory.shape_getElem? (h.allocs y) a
  simpa only [Option.map_map, Function.comp_def, Block.shape] using
    congrArg (Option.map (·.2.2.2.1)) shape

theorem escape (h : AsmViewAgree x s t) (y : N) (a : AllocId) :
    AsmViewAgree x (s.escape y a).2 (t.escape y a).2 := by
  unfold TraceState.escape
  rw [h.live y a, h.escaped]
  split <;> try exact h
  split
  · exact h
  · exact ⟨rfl, h.memories⟩

variable (μ : Nat → N)

theorem escapePtr (h : AsmViewAgree x s t) (q : Nat × Pointer) :
    AsmViewAgree x (s.escapePtr μ q) (t.escapePtr μ q) := by
  unfold TraceState.escapePtr
  split
  · exact h.escape _ _
  · exact h

theorem escapePtrs (h : AsmViewAgree x s t) (qs : List (Nat × Pointer)) :
    AsmViewAgree x (s.escapePtrs μ qs) (t.escapePtrs μ qs) := by
  induction qs generalizing s t with
  | nil => exact h
  | cons q qs ih => exact ih (h.escapePtr μ q)

theorem reachable (ms : MemSet Nat) (hx : ¬ (ms.map μ).Has x) (h : AsmViewAgree x s t)
    (k : Nat) : AsmViewAgree x (asmReach μ ms s k) (asmReach μ ms t k) := by
  induction s, k using asmReach.induct μ ms generalizing t with
  | case1 s k lt y a pair qs ih =>
    have lt' : k < t.escaped.length := h.escaped ▸ lt
    have pair' : t.escaped[k] = (y, a) := by simpa only [← h.escaped] using pair
    have ptrs : (if asmMayAccess μ ms y then s.ptrsIn y a else []) =
        (if asmMayAccess μ ms y then t.ptrsIn y a else []) := by
      split
      next allowed =>
        have ne : y ≠ x := fun e => hx (e ▸ (asmMayAccess_iff μ ms y).mp allowed)
        simp only [TraceState.ptrsIn, h.memories.2.1 y ne]
      next => rfl
    rw [asmReach.eq_def μ ms s k, dite_eq_left lt, pair, asmReach.eq_def μ ms t k, dite_eq_left lt', pair']
    change AsmViewAgree x (asmReach μ ms (s.escapePtrs μ _) (k + 1)) (asmReach μ ms (t.escapePtrs μ _) (k + 1))
    rw [← ptrs]
    exact ih (h.escapePtrs μ _)
  | case2 s k done =>
    have done' : ¬ k < t.escaped.length := h.escaped ▸ done
    rw [asmReach, dite_eq_right done, asmReach, dite_eq_right done']
    exact h

theorem view (ms : MemSet Nat) (hx : ¬ (ms.map μ).Has x) (h : AsmViewAgree x s t)
    (args : List (DVal CoreDialect)) : AsmViewAgree x (asmView μ ms s args) (asmView μ ms t args) :=
  reachable μ ms hx (h.escapePtrs μ _) 0

theorem freed (h : AsmViewAgree x s t) (y : N) (a : AllocId) :
    s.mem.freed y a = t.mem.freed y a := by
  have live := h.live y a
  unfold Memories.freed
  cases hs : (s.mem.mem y).blocks[a]? <;> cases ht : (t.mem.mem y).blocks[a]? <;>
    simp_all

theorem pointer (h : AsmViewAgree x s t) (R : Renaming N) :
    Renaming.ptr μ s.mem R = Renaming.ptr μ t.mem R := by
  funext n p
  simp only [Renaming.ptr, h.freed]

theorem worldPointer (h : AsmViewAgree x s t) : s.worldPtr μ = t.worldPtr μ := by
  have handles : s.handles = t.handles := by
    funext y a; simp only [TraceState.handles, h.escaped]
  unfold TraceState.worldPtr
  rw [handles, h.pointer μ t.handles]

theorem worldUnit (h : AsmViewAgree x s t) {u : Nat} :
    @TraceState.worldUnit _ _ _ μ s u = @TraceState.worldUnit _ _ _ μ t u := by
  funext a
  cases a <;> simp only [TraceState.worldUnit, h.worldPointer μ]

theorem keyUnit (h : AsmViewAgree x s t) {u : Nat} :
    @asmKeyUnit _ _ _ μ s u = @asmKeyUnit _ _ _ μ t u := by
  funext a
  cases a <;> simp only [asmKeyUnit, h.pointer μ (fun _ a => some a)]

theorem request (b : AsmBlock) (rs : List Ty) (args : List (DVal CoreDialect))
    (h : AsmViewAgree x s t) (hx : ¬ (b.decl.effects.reads.map μ).Has x) :
    asmRequest μ b rs args s = asmRequest μ b rs args t := by
  have read : asmReadHandles μ b.decl.effects s = asmReadHandles μ b.decl.effects t := by
    unfold asmReadHandles
    rw [h.escaped]
    congr 1
    funext ((y, a), k)
    by_cases ok : asmMayAccess μ b.decl.effects.reads y = true
    · have ne : y ≠ x := fun eq => hx (eq ▸ (asmMayAccess_iff μ _ y).mp ok)
      simp only [h.memories.2.1 y ne, h.worldUnit μ]
    · simp [ok, guard]; rfl
  simp only [asmRequest, TraceState.worldVal, h.worldPointer μ, read]

theorem key (b : AsmBlock) (rs : List Ty) (args : List (DVal CoreDialect))
    (h : AsmViewAgree x s t) (hx : ¬ (b.decl.effects.reads.map μ).Has x) :
    asmKey μ b rs args s = asmKey μ b rs args t := by
  unfold asmKey
  simp only [h.escaped]
  congr 2
  funext (y, a)
  by_cases ok : asmMayAccess μ b.decl.effects.reads y = true
  · have ne : y ≠ x := fun eq => hx (eq ▸ (asmMayAccess_iff μ _ y).mp ok)
    simp only [h.memories.2.1 y ne, h.keyUnit μ]
  · simp [ok, guard]; rfl

end AsmViewAgree
end Koan.Core
