import Koan.Core.AsmReadView

/-!
# Replaying assembly memory actions

A matching pair of stores writes the same units at the same offsets. A
matching pair of allocations starts with identical fresh units. Freeing a
heap allocation changes liveness but preserves its units. These three
facts compose even when the answer acts on the same allocation repeatedly.
-/

namespace Koan.Core

open Memory

variable {N : Type} [DecidableEq N] {w : N → Nat} {x : N}
variable {S T U V : Memories N w}

/-- Memories can represent the same map with different table orders. -/
structure AsmSameMem (S T : Memories N w) : Prop where
  frames : S.frames = T.frames
  mem : ∀ y, S.mem y = T.mem y

namespace AsmSameMem

theorem replace (h : S.AgreeOff T x) : AsmSameMem (S.set x (T.mem x)) T :=
  ⟨h.1, fun y => by
    by_cases eq : y = x
    · subst y; simp
    · exact (Memories.set_mem_ne S (T.mem x) (Ne.symm eq)).trans (h.2.1 y eq)⟩

theorem set (h : AsmSameMem S T) (y : N) (m : Memory (w y)) :
    AsmSameMem (S.set y m) (T.set y m) :=
  ⟨h.frames, fun z => by
    by_cases eq : y = z
    · subst z; simp
    · simp [Memories.set_mem_ne _ _ eq, h.mem]⟩

theorem alloc (h : AsmSameMem S T) (y : N) (n al : Nat) :
    AsmSameMem (S.alloc y .heap n al).2 (T.alloc y .heap n al).2 := by
  simpa only [Memories.alloc, reduceCtorEq, ↓reduceIte, h.mem y] using
    h.set y ((T.mem y).alloc .heap n al).2

theorem store (h : AsmSameMem S T) (y : N) (p : Pointer) (us : List (MemUnit (w y)))
    {U : Memories N w} (acted : S.store y p us 1 = .ok U) :
    ∃ V, T.store y p us 1 = .ok V ∧ AsmSameMem U V := by
  unfold Memories.store at acted ⊢
  cases hs : (S.mem y).storeAligned p us 1 with
  | error f => simp [hs, Except.map] at acted
  | ok m =>
    simp [hs, Except.map] at acted
    subst U
    exact ⟨_, by simp [← h.mem y, hs, Except.map], h.set y m⟩

end AsmSameMem

/-- At every position of the unread memory either both actions yield the
same unit or each preserves the unit its run started with. -/
structure AsmReadsMatch (x : N) (S T U V : Memories N w) : Prop where
  agree : U.AgreeOff V x
  units : ∀ a i, (U.mem x).unitAt a i = (V.mem x).unitAt a i ∨
    ((U.mem x).unitAt a i = (S.mem x).unitAt a i ∧ (V.mem x).unitAt a i = (T.mem x).unitAt a i)

namespace AsmReadsMatch

theorem refl (h : S.AgreeOff T x) : AsmReadsMatch x S T S T :=
  ⟨h, fun _ _ => .inr ⟨rfl, rfl⟩⟩

theorem trans {L R : Memories N w} (h : AsmReadsMatch x S T U V)
    (k : AsmReadsMatch x U V L R) : AsmReadsMatch x S T L R :=
  ⟨k.agree, fun a i => by
    rcases k.units a i with same | ⟨u, v⟩
    · exact .inl same
    · rw [u, v]; exact h.units a i⟩

theorem extRight {R : Memories N w} (h : AsmReadsMatch x S T U V)
    (k : AsmSameMem V R) : AsmReadsMatch x S T U R :=
  ⟨⟨h.agree.1.trans k.frames, fun y hy => (h.agree.2.1 y hy).trans (k.mem y),
    (h.agree.2.2.trans (congrArg Memory.allocs (k.mem x)))⟩, fun a i => by
    rw [← k.mem x]; exact h.units a i⟩

theorem alloc (agree : S.AgreeOff T x) (y : N) (n al : Nat) :
    AsmReadsMatch x S T (S.alloc y .heap n al).2 (T.alloc y .heap n al).2 := by
  obtain ⟨e, he, same⟩ := alloc_readsNot y .heap n al x S (T.mem x) agree.2.2.symm _ rfl
  cases he
  exact extRight ⟨same.2.1, same.2.2⟩ ((AsmSameMem.replace agree).alloc y n al)

theorem store (agree : S.AgreeOff T x) (y : N) (p : Pointer) (us : List (MemUnit (w y)))
    (hs : S.store y p us 1 = .ok U) :
    ∃ V, T.store y p us 1 = .ok V ∧ AsmReadsMatch x S T U V := by
  have acted := (store_apply y p us 1 S (.ok ((), U))).2 (.inl ⟨_, hs, rfl⟩)
  obtain ⟨e, he, same⟩ := store_readsNot y p us 1 x S (T.mem x) agree.2.2.symm _ acted
  rcases (store_apply y p us 1 _ _).1 he with ⟨R, hr, rfl⟩ | ⟨_, _, rfl⟩
  · obtain ⟨V, hv, ext⟩ := (AsmSameMem.replace agree).store y p us hr
    exact ⟨V, hv, extRight ⟨same.2.1, same.2.2⟩ ext⟩
  · exact same.elim

theorem freeShape (m : Memory u) (a : AllocId) :
    (m.free a).allocs = m.allocs.modify a fun k => (k.1, k.2.1, k.2.2.1, false, k.2.2.2.2) := by
  obtain ⟨bs⟩ := m
  unfold Memory.allocs Memory.free
  induction bs generalizing a with
  | nil => cases a <;> rfl
  | cons b bs ih =>
    cases a with
    | zero => rfl
    | succ a => exact congrArg (b.shape :: ·) (ih a)

theorem freeUnit (m : Memory u) (a b : AllocId) (i : Nat) :
    (m.free a).unitAt b i = m.unitAt b i := by
  simp only [Memory.unitAt_eq, Memory.free, List.getElem?_modify]
  split <;> cases m.blocks[b]? <;> rfl

theorem free (agree : S.AgreeOff T x) (y : N) (a : AllocId) :
    AsmReadsMatch x S T (S.free y a) (T.free y a) where
  agree := by
    refine ⟨agree.1, fun z hz => ?_, ?_⟩
    · by_cases eq : y = z
      · subst z; simp [Memories.free, agree.2.1 y hz]
      · simp [Memories.free, Memories.set_mem_ne _ _ eq, agree.2.1 z hz]
    · by_cases eq : y = x
      · subst y; simp [Memories.free, freeShape, agree.2.2]
      · simp [Memories.free, Memories.set_mem_ne _ _ eq, agree.2.2]
  units b i := by
    apply Or.inr
    by_cases eq : y = x
    · subst y; simp [Memories.free, freeUnit]
    · simp [Memories.free, Memories.set_mem_ne _ _ eq]

end AsmReadsMatch
variable {s t after : TraceState N w} (μ : Nat → N)

theorem asmPermitted_congr (e : Effects Nat) (h : s.escaped = t.escaped) (a : WorldAct) :
    asmActionPermitted μ e s a = asmActionPermitted μ e t a := by
  cases a <;> simp only [asmActionPermitted, h]

theorem asmFree_live (h : AsmViewAgree x s t) (y : N) (a : AllocId)
    {b : Memory.Block (w y)} (hb : (s.mem.mem y).blocks[a]? = some b)
    (heap : b.kind = .heap) (live : b.live = true) :
    ∃ c, (t.mem.mem y).blocks[a]? = some c ∧ c.kind = .heap ∧ c.live = true := by
  have shape := Memory.shape_getElem? (h.allocs y) a
  rw [hb] at shape
  cases hc : (t.mem.mem y).blocks[a]? with
  | none => simp [hc] at shape
  | some c =>
    simp only [hc, Option.map_some, Option.some.injEq, Block.shape, Prod.mk.injEq] at shape
    exact ⟨c, rfl, shape.1 ▸ heap, shape.2.2.2.1 ▸ live⟩

/-- Each action accepted on the left has a corresponding successful action
on the right. The external naming of allocations is identical afterwards. -/
theorem asmAction_replay {e : Effects Nat} (h : AsmViewAgree x s t) {a : WorldAct}
    (acted : applyAsmAction μ e s a = some after) :
    ∃ next, applyAsmAction μ e t a = some next ∧
      after.escaped = next.escaped ∧ AsmReadsMatch x s.mem t.mem after.mem next.mem := by
  unfold applyAsmAction at acted ⊢
  rw [← asmPermitted_congr μ e h.escaped]
  split at acted <;> rename_i allowed
  · rw [ite_eq_left allowed]
    cases a with
    | alloc n count k =>
      cases acted
      refine ⟨_, rfl, ?_, AsmReadsMatch.alloc h.memories _ _ _⟩
      simp only [h.escaped, Memory.length_of_allocs (h.allocs (μ n))]
    | store handle offset units =>
      cases hp : s.escaped[handle]? with
      | none => simp [WorldAct.apply, hp] at acted
      | some p =>
        obtain ⟨y, a⟩ := p
        simp only [WorldAct.apply, hp] at acted
        cases hu : units.mapM (WUnit.resolve μ s.escaped (w y)) with
        | none => simp [hu] at acted
        | some us =>
          cases hs : s.mem.store y ⟨some a, offset⟩ us 1 with
          | error f => simp [hu, hs] at acted
          | ok mem =>
            simp [hu, hs] at acted
            subst after
            obtain ⟨mem', ht, same⟩ := AsmReadsMatch.store h.memories y _ us hs
            exact ⟨{t with mem := mem'}, by simp [WorldAct.apply, ← h.escaped, hp, hu, ht], h.escaped, same⟩
    | free handle =>
      cases hp : s.escaped[handle]? with
      | none => simp [WorldAct.apply, hp] at acted
      | some p =>
        obtain ⟨y, a⟩ := p
        cases hb : (s.mem.mem y).blocks[a]? with
        | none => simp [WorldAct.apply, hp, hb] at acted
        | some b =>
          by_cases live : b.kind = .heap ∧ b.live = true
          · simp [WorldAct.apply, hp, hb, live.1, live.2] at acted
            subst after
            obtain ⟨c, hc, hk, hl⟩ := asmFree_live h y a hb live.1 live.2
            exact ⟨{t with mem := t.mem.free y a}, by simp [WorldAct.apply, ← h.escaped, hp, hc, hk, hl], h.escaped,
              AsmReadsMatch.free h.memories _ _⟩
          · simp [WorldAct.apply, hp, hb, live] at acted
  · cases acted

/-- The matching memory action condition composes over an answer, while the
escaped-list equality gives the premise needed by the next action. -/
theorem asmActions_replay {α : Type} (step : TraceState N w → α → Option (TraceState N w))
    (ok : ∀ {s t a after}, AsmViewAgree x s t → step s a = some after →
      ∃ next, step t a = some next ∧ after.escaped = next.escaped ∧
        AsmReadsMatch x s.mem t.mem after.mem next.mem)
    (actions : List α) (h : AsmViewAgree x s t) (acted : actions.foldlM step s = some after) :
    ∃ next, actions.foldlM step t = some next ∧ after.escaped = next.escaped ∧
      AsmReadsMatch x s.mem t.mem after.mem next.mem := by
  induction actions generalizing s t with
  | nil => cases acted; exact ⟨t, rfl, h.escaped, AsmReadsMatch.refl h.memories⟩
  | cons a rest ih =>
    cases ha : step s a with
    | none => simp [List.foldlM_cons, ha] at acted
    | some mid =>
      simp [List.foldlM_cons, ha] at acted
      obtain ⟨mid', ha', esc, same⟩ := ok h ha
      obtain ⟨next, hn, esc', same'⟩ := ih ⟨esc, same.agree⟩ acted
      exact ⟨next, by simp [List.foldlM_cons, ha', hn], esc', same.trans same'⟩

end Koan.Core
