import Koan.Core.AsmValueLaws
import Koan.Execution.AddressObligations
import Koan.Execution.MemoryStoreLaws
import Koan.Execution.MemoryAllocLaws

/-!
# An assembly answer's memory effects

Each memory action preserves the contents of allocations outside the
declared write set and the allocation inventory outside the declared
allocation set. A sequence of actions preserves both properties, so the op meets the
dialect's write, allocation and address obligations (`asm_writesNot`,
`asm_allocatesNot`, `asm_keepsAddrs`).
-/

namespace Koan.Core

open Memory

variable {N : Type} [DecidableEq N] {w : N → Nat} (μ : Nat → N)

theorem asmMayAccess_iff (ms : MemSet Nat) (x : N) : asmMayAccess μ ms x = true ↔ (ms.map μ).Has x := by
  cases ms <;> simp [asmMayAccess, MemSet.map, MemSet.Has]

structure AsmMemoryAllowed (e : Effects Nat) (s t : Memories N w) : Prop where
  addresses : ∀ x a, (t.mem x).addrOf a = (s.mem x).addrOf a
  rebuilds : ∀ x, t.rebuilds x = s.rebuilds x
  writes : ∀ x, ¬ (e.writes.map μ).Has x → (s.mem x).contents <+: (t.mem x).contents
  allocates : ∀ x, ¬ (e.allocates.map μ).Has x →
    (t.mem x).allocs = (s.mem x).allocs ∧ t.framesOf x = s.framesOf x

theorem AsmMemoryAllowed.refl (e : Effects Nat) (s : Memories N w) : AsmMemoryAllowed μ e s s :=
  ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ => prefix_refl _, fun _ _ => ⟨rfl, rfl⟩⟩

theorem AsmMemoryAllowed.trans {e : Effects Nat} {s t u : Memories N w}
    (h : AsmMemoryAllowed μ e s t) (k : AsmMemoryAllowed μ e t u) : AsmMemoryAllowed μ e s u :=
  ⟨fun x a => (k.addresses x a).trans (h.addresses x a), fun x => (k.rebuilds x).trans (h.rebuilds x),
    fun x hx => (h.writes x hx).trans (k.writes x hx), fun x hx =>
    ⟨(k.allocates x hx).1.trans (h.allocates x hx).1, (k.allocates x hx).2.trans (h.allocates x hx).2⟩⟩

theorem asmAlloc_allowed {e : Effects Nat} {n : Nat} (count align : Nat) (s : Memories N w)
    (allowed : asmMayAccess μ e.allocates (μ n) = true) :
    AsmMemoryAllowed μ e s (s.alloc (μ n) .heap count align).2 where
  addresses x a := alloc_exposesNot (μ n) .heap count align x s _ _ rfl a
  rebuilds x := alloc_rebuildsNot (μ n) .heap count align x s _ _ rfl
  writes x _ := alloc_writesNot (μ n) .heap count align x s _ _ rfl
  allocates x hx :=
    alloc_allocatesNot (μ n) .heap count align (y := x) (fun eq => by subst x; exact hx ((asmMayAccess_iff μ _ _).mp allowed)) s _ _ rfl

theorem asmStore_allowed {e : Effects Nat} {x : N} (p : Pointer) (us : List (MemUnit (w x)))
    {s t : Memories N w} (allowed : asmMayAccess μ e.writes x = true)
    (hs : s.store x p us 1 = .ok t) : AsmMemoryAllowed μ e s t := by
  have acted := (store_apply x p us 1 s (.ok ((), t))).2 (.inl ⟨t, hs, rfl⟩)
  exact ⟨fun y a => store_exposesNot x p us 1 y s _ _ acted a,
    fun y => store_rebuildsNot x p us 1 y s _ _ acted, fun y hy => store_writesNot x p us 1 (y := y) (fun eq => by subst y; exact hy ((asmMayAccess_iff μ _ _).mp allowed)) s _ _ acted,
    fun y _ => store_allocatesNot x p us 1 y s _ _ acted⟩

theorem free_keeps_contents (m : Memory u) (a : AllocId) : (m.free a).contents = m.contents := by
  unfold Memory.free Memory.contents
  obtain ⟨bs⟩ := m
  induction bs generalizing a with
  | nil => cases a <;> rfl
  | cons b bs ih =>
    cases a with
    | zero => rfl
    | succ a => exact congrArg (b.units :: ·) (ih a)

theorem asmFree_allowed {e : Effects Nat} {x : N} (a : AllocId) (s : Memories N w)
    (allowed : asmMayAccess μ e.allocates x = true) : AsmMemoryAllowed μ e s (s.free x a) where
  addresses y b := free_exposesNot x a y s _ _ rfl b
  rebuilds _ := rfl
  writes y _ := by
    by_cases h : x = y
    · subst y
      simp only [Memories.free, Memories.set_mem_self, free_keeps_contents]
      exact prefix_refl _
    · simp only [Memories.free, Memories.set_mem_ne _ _ h]
      exact prefix_refl _
  allocates y hy := by
    have h : x ≠ y := fun eq => hy (eq ▸ (asmMayAccess_iff μ _ _).mp allowed)
    exact ⟨congrArg Memory.allocs (Memories.set_mem_ne _ _ h), rfl⟩

theorem asmAction_allowed {e : Effects Nat} {s t : TraceState N w} {a : WorldAct}
    (h : applyAsmAction μ e s a = some t) : AsmMemoryAllowed μ e s.mem t.mem := by
  unfold applyAsmAction at h
  split at h
  next ok =>
    cases a with
    | alloc n count k =>
      cases h
      exact asmAlloc_allowed μ count (2 ^ k) s.mem ok
    | store handle offset units =>
      cases hp : s.escaped[handle]? with
      | none => simp [asmActionPermitted, hp] at ok
      | some p =>
        obtain ⟨x, a⟩ := p
        simp only [asmActionPermitted, hp, Option.any_some] at ok
        simp [WorldAct.apply, hp] at h
        cases hu : units.mapM (WUnit.resolve μ s.escaped (w x)) with
        | none => simp [hu] at h
        | some us =>
          cases hs : s.mem.store x ⟨some a, offset⟩ us 1 with
          | error f => simp [hu, hs] at h
          | ok mem =>
            simp [hu, hs] at h
            cases h
            exact asmStore_allowed μ _ us ok hs
    | free handle =>
      cases hp : s.escaped[handle]? with
      | none => simp [asmActionPermitted, hp] at ok
      | some p =>
        obtain ⟨x, a⟩ := p
        simp only [asmActionPermitted, hp, Option.any_some] at ok
        simp [WorldAct.apply, hp] at h
        cases hb : (s.mem.mem x).blocks[a]? with
        | none => simp [hb] at h
        | some b =>
          by_cases live : b.kind = .heap ∧ b.live = true
          · simp [hb, live.1, live.2] at h
            cases h
            exact asmFree_allowed μ a s.mem ok
          · simp [hb, live] at h
  next => cases h

/-- Composition applies to ordinary world actions and to actions resolved
from a stable keyed answer. -/
theorem asmActions_allowed {e : Effects Nat} {α : Type}
    (step : TraceState N w → α → Option (TraceState N w))
    (ok : ∀ {s a t}, step s a = some t → AsmMemoryAllowed μ e s.mem t.mem)
    (actions : List α) {s t : TraceState N w} (h : actions.foldlM step s = some t) :
    AsmMemoryAllowed μ e s.mem t.mem := by
  induction actions generalizing s with
  | nil => cases h; exact AsmMemoryAllowed.refl μ _ _
  | cons a rest ih =>
    cases ha : step s a with
    | none => simp [List.foldlM_cons, ha] at h
    | some next =>
      simp [List.foldlM_cons, ha] at h
      exact (ok ha).trans μ (ih h)

theorem finishAsm_mem {b : AsmBlock} {rs args} {s view after returned : TraceState N w} {reply vs}
    (h : finishAsm μ b rs args s view after reply = some (vs, returned)) : returned.mem = after.mem := by
  simp only [finishAsm, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, _, he⟩ := h
  cases he
  rfl

theorem traceAsm_memory {b : AsmBlock} {oracle : AsmOracle N} {rs args vs tr}
    {s after : TraceState N w} (h : traceAsm μ oracle b rs args s (.ok (vs, tr, after))) :
    AsmMemoryAllowed μ b.decl.effects s.mem after.mem := by
  let view := asmView μ b.decl.effects.reads s args
  have hm : view.mem = s.mem := asmView_mem μ _ _ _
  rw [← hm]
  unfold traceAsm at h
  split at h
  · rcases h with ⟨a, _, _, hr, he⟩ | ⟨_, _, he⟩
    · cases he
      simp only [answerAsm, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
      obtain ⟨t, hacts, hfin⟩ := hr
      rw [finishAsm_mem μ hfin]
      exact asmActions_allowed μ _ (fun h => asmAction_allowed μ h) a.2 hacts
    · cases he
  · dsimp only at h
    split at h
    · exact h.elim
    · cases h.2
    · obtain ⟨_, _, hr, he⟩ := h
      cases he
      simp only [answerPureAsm, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
      obtain ⟨t, hacts, _, _, hfin⟩ := hr
      rw [finishAsm_mem μ hfin]
      apply asmActions_allowed μ _ _ _ hacts
      intro st a next ha
      simp only [Option.bind_eq_some_iff] at ha
      obtain ⟨resolved, _, applied⟩ := ha
      exact asmAction_allowed μ applied

theorem asmMemoryStep_allowed {b : AsmBlock} {ts rs} {args : HVector toType ts} {vs : HVector toType rs}
    {s after : Memories N w} (h : asmMemoryStep μ b ts rs args s (.ok (vs, after))) :
    AsmMemoryAllowed μ b.decl.effects s after := by
  obtain ⟨st, ⟨oracle, tr, hh⟩, rfl⟩ := h
  exact traceAsm_memory μ hh

theorem asm_writesNot (b : AsmBlock) (ts rs : List Ty) (lay : N → MemLayout)
    (ρ : Nat → N) (L : RunItems) (x : N) (hx : ¬ (b.decl.effects.writes.map ρ).Has x) :
    OwnRuleHas lay ρ L (WritesNot x) (d := CoreDialect) (.asmBlock b ts rs) :=
  fun _ => ⟨fun _ _ _ _ acted => (asmMemoryStep_allowed ρ acted).writes x hx, fun ht => nomatch ht⟩

theorem asm_allocatesNot (b : AsmBlock) (ts rs : List Ty) (lay : N → MemLayout)
    (ρ : Nat → N) (L : RunItems) (x : N) (hx : ¬ (b.decl.effects.allocates.map ρ).Has x) :
    OwnRuleHas lay ρ L (AllocatesNot x) (d := CoreDialect) (.asmBlock b ts rs) :=
  fun _ => ⟨fun _ _ _ _ acted => (asmMemoryStep_allowed ρ acted).allocates x hx, fun ht => nomatch ht⟩

theorem asm_keepsAddrs (b : AsmBlock) (ts rs : List Ty) (lay : N → MemLayout)
    (ρ : Nat → N) (L : RunItems) (x : N) :
    OwnRuleHas lay ρ L (KeepsAddrs x) (d := CoreDialect) (.asmBlock b ts rs) :=
  fun _ => ⟨fun _ => ⟨fun _ _ _ acted => (asmMemoryStep_allowed ρ acted).addresses x,
    fun _ _ _ acted => (asmMemoryStep_allowed ρ acted).rebuilds x⟩, fun ht => nomatch ht⟩

end Koan.Core
