import Koan.Core.AsmReadActions

/-!
# An assembly block does not read an omitted memory

The same answer can be replayed after replacing the units of any memory the
block cannot read. The shapes of its allocations and all its handles remain
the same, so the two executions agree on the returned values and on every
unit written or allocated by that answer. Projected to the memory execution,
the op reads no memory its effects omit (`asm_readsNot`).
-/

namespace Koan.Core

open Memory

variable {N : Type} [DecidableEq N] {w : N → Nat} (μ : Nat → N)
variable {s t : TraceState N w} {x : N}

theorem asmResolveAction_congr (start : Nat) (h : s.escaped = t.escaped) (a : AsmAction) :
    a.resolve μ start s = a.resolve μ start t := by
  obtain ⟨_, sl⟩ := s
  obtain ⟨_, tl⟩ := t
  change sl = tl at h
  subst tl
  rfl

theorem asmResolveValue_congr (start : Nat) (h : s.escaped = t.escaped) :
    AsmValue.resolve μ start s = AsmValue.resolve μ start t := by
  obtain ⟨_, sl⟩ := s
  obtain ⟨_, tl⟩ := t
  change sl = tl at h
  subst tl
  rfl

theorem AsmViewAgree.writable (h : AsmViewAgree x s t) (writes : MemSet Nat) (fresh : Bool) :
    asmWritable μ writes s.mem fresh = asmWritable μ writes t.mem fresh := by
  funext (y, a)
  have shape := Memory.shape_getElem? (h.allocs y) a
  unfold asmWritable
  cases hs : (s.mem.mem y).blocks[a]? with
  | none => cases ht : (t.mem.mem y).blocks[a]? <;> simp [hs, ht] at shape ⊢
  | some sb =>
    cases ht : (t.mem.mem y).blocks[a]? with
    | none => simp [hs, ht] at shape
    | some tb =>
      have eq := Option.some.inj (by simpa only [hs, ht, Option.map_some] using shape)
      have live := congrArg (·.2.2.2.1) eq
      have cst := congrArg (·.2.2.2.2) eq
      have len := congrArg (·.2.2.1) eq
      change sb.live = tb.live at live
      change sb.const = tb.const at cst
      change sb.units.length = tb.units.length at len
      have empty : sb.units.isEmpty = tb.units.isEmpty := by
        apply Bool.eq_iff_iff.mpr
        rw [List.isEmpty_iff_length_eq_zero, List.isEmpty_iff_length_eq_zero, len]
      simp only [Option.any_some, live, cst, empty]

theorem asmEscapes_congr (e : Effects Nat) (h : AsmViewAgree x s t) {u v : TraceState N w}
    (after : AsmViewAgree x u v) (fresh : List (N × AllocId)) :
    asmEscapes μ e s u fresh = asmEscapes μ e t v fresh := by
  simp only [asmEscapes, h.escaped, h.writable μ, after.writable μ]

theorem finishAsm_replay (b : AsmBlock) (rs : List Ty) (args : List (DVal CoreDialect))
    {view view' after after' final : TraceState N w} {vs reply}
    (hs : AsmViewAgree x s t) (hv : view.escaped = view'.escaped)
    (ha : AsmViewAgree x after after')
    (acted : finishAsm μ b rs args s view after reply = some (vs, final)) :
    finishAsm μ b rs args t view' after' reply = some (vs, {after' with escaped := final.escaped}) := by
  have hr : readReply μ after rs reply = readReply μ after' rs reply := by
    simp only [readReply, TraceState.fromWorldPtr_congr μ ha.escaped]
  simp only [finishAsm, Option.bind_eq_bind, Option.bind_eq_some_iff] at acted ⊢
  obtain ⟨values, got, pass, guardOk, heq⟩ := acted
  cases heq
  refine ⟨vs, hr ▸ got, pass, guardOk, ?_⟩
  simp only [← hs.escaped, ← hv, ← ha.escaped, asmEscapes_congr μ _ hs ha]
  rfl

theorem answerAsm_replay (b : AsmBlock) (rs : List Ty) (args : List (DVal CoreDialect))
    {view view' final : TraceState N w} {vs reply}
    (hs : AsmViewAgree x s t) (hv : AsmViewAgree x view view')
    (acted : answerAsm μ b rs args s view reply = some (vs, final)) :
    ∃ final', answerAsm μ b rs args t view' reply = some (vs, final') ∧
      AsmReadsMatch x view.mem view'.mem final.mem final'.mem := by
  simp only [answerAsm, Option.bind_eq_bind, Option.bind_eq_some_iff] at acted ⊢
  obtain ⟨after, run, finish⟩ := acted
  obtain ⟨after', run', esc, same⟩ := asmActions_replay (applyAsmAction μ b.decl.effects)
    (fun h k => asmAction_replay μ h k) reply.2 hv run
  exact ⟨_, ⟨after', run', finishAsm_replay μ b rs args hs hv.escaped ⟨esc, same.agree⟩ finish⟩,
    finishAsm_mem μ finish ▸ same⟩

theorem keyedAction_replay (start : Nat) (e : Effects Nat) (h : AsmViewAgree x s t)
    {a : AsmAction} {after : TraceState N w}
    (acted : (a.resolve μ start s).bind (applyAsmAction μ e s) = some after) :
    ∃ next, (a.resolve μ start t).bind (applyAsmAction μ e t) = some next ∧
      after.escaped = next.escaped ∧ AsmReadsMatch x s.mem t.mem after.mem next.mem := by
  simp only [Option.bind_eq_some_iff] at acted ⊢
  obtain ⟨action, resolved, applied⟩ := acted
  obtain ⟨next, k, esc, same⟩ := asmAction_replay μ h applied
  exact ⟨next, ⟨action, asmResolveAction_congr μ _ h.escaped _ ▸ resolved, k⟩, esc, same⟩

theorem answerPureAsm_replay (b : AsmBlock) (rs : List Ty) (args : List (DVal CoreDialect))
    {view view' final : TraceState N w} {vs reply}
    (hs : AsmViewAgree x s t) (hv : AsmViewAgree x view view')
    (acted : answerPureAsm μ b rs args s view reply = some (vs, final)) :
    ∃ final', answerPureAsm μ b rs args t view' reply = some (vs, final') ∧
      AsmReadsMatch x view.mem view'.mem final.mem final'.mem := by
  simp only [answerPureAsm, Option.bind_eq_bind, Option.bind_eq_some_iff] at acted ⊢
  rw [← hv.escaped]
  obtain ⟨after, run, values, resolved, finish⟩ := acted
  obtain ⟨after', run', esc, same⟩ := asmActions_replay
    (fun st a => (AsmAction.resolve μ view.escaped.length st a).bind (applyAsmAction μ b.decl.effects st))
    (fun h ha => keyedAction_replay μ _ _ h ha) reply.actions hv run
  exact ⟨_, ⟨after', run', values, asmResolveValue_congr μ _ esc ▸ resolved,
    finishAsm_replay μ b rs args hs hv.escaped ⟨esc, same.agree⟩ finish⟩, finishAsm_mem μ finish ▸ same⟩

theorem traceAsm_unread_return {oracle : AsmOracle N} {b : AsmBlock} {rs args vs acts}
    {after : TraceState N w} (h : AsmViewAgree x s t) (hx : ¬ (b.decl.effects.reads.map μ).Has x)
    (acted : traceAsm μ oracle b rs args s (.ok (vs, acts, after))) :
    ∃ next, traceAsm μ oracle b rs args t (.ok (vs, acts, next)) ∧
      AsmReadsMatch x s.mem t.mem after.mem next.mem := by
  let view := asmView μ b.decl.effects.reads s args
  let view' := asmView μ b.decl.effects.reads t args
  have hv : AsmViewAgree x view view' := h.view μ _ hx _
  have mem : view.mem = s.mem := asmView_mem μ _ _ _
  have mem' : view'.mem = t.mem := asmView_mem μ _ _ _
  unfold traceAsm at acted ⊢
  split at acted <;> rename_i observable
  · simp only [observable, ↓reduceIte]
    rcases acted with ⟨a, _, _, hr, he⟩ | ⟨_, _, he⟩
    · cases he
      obtain ⟨next, replay, same⟩ := answerAsm_replay μ b rs args h hv hr
      exact ⟨next, .inl ⟨a, vs, next, replay, by rw [← hv.request μ b rs args hx]⟩,
        mem ▸ mem' ▸ same⟩
    · cases he
  · simp only [observable]
    dsimp only at acted
    have key := hv.key μ b rs args hx
    dsimp [view, view'] at key
    rw [← key]
    split at acted <;> rename_i owner
    · exact acted.elim
    · cases acted.2
    · obtain ⟨_, _, hr, he⟩ := acted
      cases he
      obtain ⟨next, replay, same⟩ := answerPureAsm_replay μ b rs args h hv hr
      exact ⟨next, ⟨_, _, replay, rfl⟩, mem ▸ mem' ▸ same⟩

theorem traceAsm_unread_ub {oracle : AsmOracle N} {b : AsmBlock} {rs args acts reason}
    (h : AsmViewAgree x s t) (hx : ¬ (b.decl.effects.reads.map μ).Has x)
    (acted : traceAsm μ oracle b rs args s (.error (reason, acts))) :
    traceAsm μ oracle b rs args t (.error (reason, acts)) := by
  have hv := h.view μ b.decl.effects.reads hx args
  unfold traceAsm at acted ⊢
  split at acted <;> rename_i observable
  · simp only [observable, ↓reduceIte]
    rcases acted with ⟨_, _, _, _, he⟩ | ⟨r, hub, he⟩
    · cases he
    · exact .inr ⟨r, hub, (hv.request μ b rs args hx) ▸ he⟩
  · simp only [observable, ← hv.key μ b rs args hx]
    dsimp only at acted
    split at acted <;> rename_i result
    · exact acted.elim
    · exact acted
    · obtain ⟨_, _, _, he⟩ := acted
      cases he

theorem asmMemoryStep_readsNot (b : AsmBlock) (ts rs : List Ty) (args : HVector toType ts)
    (hx : ¬ (b.decl.effects.reads.map μ).Has x) :
    ReadsNot (unit := w) x (asmMemoryStep μ b ts rs args) := by
  intro S m shape e acted
  have h : AsmViewAgree x (TraceState.init S) (TraceState.init (S.set x m)) := by
    refine ⟨rfl, rfl, fun y ne => ?_, ?_⟩
    · exact (Memories.set_mem_ne S m (Ne.symm ne)).symm
    · simpa only [TraceState.init, Memories.set_mem_self] using shape.symm
  cases e with
  | ub reason =>
    obtain ⟨oracle, tr, path⟩ := acted
    exact ⟨.ub reason, ⟨oracle, tr, traceAsm_unread_ub μ h hx path⟩, rfl⟩
  | ok pair =>
    obtain ⟨vs, mem⟩ := pair
    obtain ⟨st, ⟨oracle, tr, path⟩, rfl⟩ := acted
    obtain ⟨next, replay, same⟩ := traceAsm_unread_return μ h hx path
    refine ⟨.ok (vs, next.mem), ⟨next, ⟨oracle, tr, replay⟩, rfl⟩, rfl, same.agree, ?_⟩
    intro a i
    simpa only [TraceState.init, Memories.set_mem_self] using same.units a i

theorem asm_readsNot (b : AsmBlock) (ts rs : List Ty) (lay : N → MemLayout)
    (ρ : Nat → N) (L : RunItems) (x : N) (hx : ¬ (b.decl.effects.reads.map ρ).Has x) :
    OwnRuleHas lay ρ L (ReadsNot x) (d := CoreDialect) (.asmBlock b ts rs) :=
  fun args => ⟨fun _ => asmMemoryStep_readsNot ρ b ts rs args hx, fun ht => nomatch ht⟩

end Koan.Core
