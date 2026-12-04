import Koan.Core.AsmReadRenaming
import Koan.Execution.ObserveEnd

/-! # The memory capabilities of matching assembly requests

A capability concerns only the declared memory primitives. At each finite
sequence of permitted allocations, frees and stores, the same public actions
can run and leave corresponding blocks and handles. The instruction's answer,
result types, poison policy, escape policy and private oracle are checked
separately. A newly allocated pair must be covered by the same renaming.
-/

namespace Koan.Core

open Memory

variable {N : Type} [DecidableEq N] {w : N → Nat} (μ : Nat → N) {R : Renaming N}
    {s t : TraceState N w}

/-- Related allocations have the ordinary observable shape and contents,
and the same constness used to authorize a write. -/
structure AsmMemoryUnder (R : Renaming N) (s t : Memories N w) : Prop where
  blocks : ∀ n a b, R n a = some b →
    Block.OptSeenIn .ignore (R.ptr μ s) (s.mem n).blocks[a]? (t.mem n).blocks[b]?
  const : ∀ n a b, R n a = some b → ∀ u v, (s.mem n).blocks[a]? = some u →
    (t.mem n).blocks[b]? = some v → u.const = v.const
  covers : ∀ n a b, R n a = some b → ∀ u, (s.mem n).blocks[a]? = some u → u.live →
    ∀ x p, (x,p) ∈ HasPtrs.ptrs u.units → R.Covers μ s x p

structure AsmStateUnder (R : Renaming N) (s t : TraceState N w) : Prop where
  mem : AsmMemoryUnder μ R s.mem t.mem
  handles : AsmHandlesUnder R s.escaped t.escaped

/-- Only permitted primitive actions participate. The empty prefix checks
the incoming view, including every temporary operand handle. -/
def AsmCapabilitiesUnder (R : Renaming N) (e : Effects Nat) (s t : TraceState N w) : Prop :=
  ∀ actions : List WorldAct, ∀ after, actions.foldlM (applyAsmAction μ e) t = some after →
    ∃ before, actions.foldlM (applyAsmAction μ e) s = some before ∧ AsmStateUnder μ R before after

/-- A read-only or access-free request grants no world action. Its input
states therefore already describe every permitted prefix. -/
theorem AsmCapabilitiesUnder.readOnly {e : Effects Nat} (writes : e.writes = .these [])
    (allocs : e.allocates = .these []) (initial : AsmStateUnder μ R s t) :
    AsmCapabilitiesUnder μ R e s t := by
  intro actions target done_
  cases actions with
  | nil => cases done_; exact ⟨s, rfl, initial⟩
  | cons a rest =>
    have denied : asmActionPermitted μ e t a = false := by
      cases a with
      | alloc _ _ _ => simp [asmActionPermitted, allocs, asmMayAccess]
      | store h _ _ | free h =>
        cases slot : t.escaped[h]? <;> simp [asmActionPermitted, slot, writes, allocs, asmMayAccess]
    simp [List.foldlM_cons, applyAsmAction, denied] at done_

theorem AsmCapabilitiesUnder.state {e} (h : AsmCapabilitiesUnder μ R e s t) : AsmStateUnder μ R s t := by
  obtain ⟨st, done_, related⟩ := h [] t rfl
  cases done_
  exact related

theorem AsmCapabilitiesUnder.step {e} (h : AsmCapabilitiesUnder μ R e s t)
    {action next} (acted : applyAsmAction μ e t action = some next) :
    ∃ source, applyAsmAction μ e s action = some source ∧ AsmCapabilitiesUnder μ R e source next := by
  obtain ⟨source, sourceStep, _⟩ := h [action] next (by simpa using acted)
  have ss : applyAsmAction μ e s action = some source := by simpa using sourceStep
  refine ⟨source, ss, fun tail after done_ => ?_⟩
  have full : (action::tail).foldlM (applyAsmAction μ e) t = some after := by
    simp [List.foldlM_cons, acted, done_]
  obtain ⟨before, sourceFull, related⟩ := h _ _ full
  exact ⟨before, by simpa [List.foldlM_cons, ss] using sourceFull, related⟩

theorem AsmMemoryUnder.writable {sm tm : Memories N w} (h : AsmMemoryUnder μ R sm tm)
    (writes : MemSet Nat) (fresh : Bool) {n a b} (mapped : R n a = some b) :
    asmWritable μ writes sm fresh (n,a) = asmWritable μ writes tm fresh (n,b) := by
  have seen := h.blocks n a b mapped
  cases src : (sm.mem n).blocks[a]? with
  | none =>
    cases dst : (tm.mem n).blocks[b]? with
    | none => simp [asmWritable, src, dst]
    | some v => simp [src, dst, Block.OptSeenIn] at seen
  | some u =>
    cases dst : (tm.mem n).blocks[b]? with
    | none => simp [src, dst, Block.OptSeenIn] at seen
    | some v =>
      rw [src, dst] at seen
      have empty : u.units.isEmpty = v.units.isEmpty := by
        apply Bool.eq_iff_iff.mpr
        rw [List.isEmpty_iff_length_eq_zero, List.isEmpty_iff_length_eq_zero, seen.2.2.2.1]
      simp only [asmWritable, src, dst, Option.any_some, seen.2.2.1, empty, h.const n a b mapped u v src dst]

end Koan.Core
