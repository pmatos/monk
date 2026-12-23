import Koan.Execution.MemoryPathsFrom

/-!
# A call with memory, one place at a time

A call with memory, once its callee is entered at its entry block's ops,
does what `Func.callBody` says, read from given memories: each result gets
its slot from the caller's memories; a frame is entered; the callee
receives its arguments, and its ops run on them; and on each return the
call gives its results, given their slots, and the frame is left. Each
step goes on from the memories the step before it ended with, and each may
hit UB. `Func.MemCallPath` names each way such a call ends, and a path of
`Func.memCall` is exactly one of them (`Func.memCall_iff`). A run theorem
about calls with memory reasons through these ways, so that a dialect's
places of a signature (#53) are steps of the call like any other.
-/

namespace Koan

open SetM Memory

variable {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem]
  {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d (StateT (Memories Mem unit) SetM)]

/-- The ways a call with memory of `g` on `args`, entered at its entry
block's ops `body`, ends from `S`: UB where a result gets its slot, where
the callee receives its arguments, in its ops, or where the call gives its
results; any other end of its ops, which is the call's; or a return of its
ops whose results the call gives, with the frame left. -/
inductive Func.MemCallPath (M : Module d) (n : Nat) (g : Func d) (args : List (DVal d))
    (body : List (Operation d)) (S : Memories Mem unit) :
    Ev (Except Stuck (Result ((List (DVal d) × Memories Mem unit) × Nat))) → Prop
  | slotUB {r : String} :
      resultSlots (m := StateT (Memories Mem unit) SetM) g.resultAttrsAll g.results S (.ub r) →
      Func.MemCallPath M n g args body S (.ub r)
  | enterUB {slots : List (Option (DVal d))} {S₁ : Memories Mem unit} {r : String} :
      resultSlots (m := StateT (Memories Mem unit) SetM) g.resultAttrsAll g.results S
        (.ok (slots, S₁)) →
      enterArgs (m := StateT (Memories Mem unit) SetM) g.paramAttrsAll args S₁.enter (.ub r) →
      Func.MemCallPath M n g args body S (.ub r)
  | body {slots : List (Option (DVal d))} {S₁ : Memories Mem unit} {args' : List (DVal d)}
      {S₂ : Memories Mem unit} {e : Ev (Except Stuck (Result ((List (DVal d) × Memories Mem unit) × Nat)))} :
      resultSlots (m := StateT (Memories Mem unit) SetM) g.resultAttrsAll g.results S
        (.ok (slots, S₁)) →
      enterArgs (m := StateT (Memories Mem unit) SetM) g.paramAttrsAll args S₁.enter
        (.ok (args', S₂)) →
      (Func.memOps M n g (g.bindParams args') body S₂).run e → (∀ p, e ≠ .ok (.ok (.ret p))) →
      Func.MemCallPath M n g args body S e
  | leaveUB {slots : List (Option (DVal d))} {S₁ : Memories Mem unit} {args' : List (DVal d)}
      {S₂ : Memories Mem unit} {vs : List (DVal d)} {S₃ : Memories Mem unit} {k : Nat} {r : String} :
      resultSlots (m := StateT (Memories Mem unit) SetM) g.resultAttrsAll g.results S
        (.ok (slots, S₁)) →
      enterArgs (m := StateT (Memories Mem unit) SetM) g.paramAttrsAll args S₁.enter
        (.ok (args', S₂)) →
      (Func.memOps M n g (g.bindParams args') body S₂).run (.ok (.ok (.ret ((vs, S₃), k)))) →
      leaveResults (m := StateT (Memories Mem unit) SetM) g.resultAttrsAll slots vs S₃ (.ub r) →
      Func.MemCallPath M n g args body S (.ub r)
  | ret {slots : List (Option (DVal d))} {S₁ : Memories Mem unit} {args' : List (DVal d)}
      {S₂ : Memories Mem unit} {vs : List (DVal d)} {S₃ : Memories Mem unit} {k : Nat}
      {ws : List (DVal d)} {S₄ : Memories Mem unit} :
      resultSlots (m := StateT (Memories Mem unit) SetM) g.resultAttrsAll g.results S
        (.ok (slots, S₁)) →
      enterArgs (m := StateT (Memories Mem unit) SetM) g.paramAttrsAll args S₁.enter
        (.ok (args', S₂)) →
      (Func.memOps M n g (g.bindParams args') body S₂).run (.ok (.ok (.ret ((vs, S₃), k)))) →
      leaveResults (m := StateT (Memories Mem unit) SetM) g.resultAttrsAll slots vs S₃
        (.ok (ws, S₄)) →
      Func.MemCallPath M n g args body S (.ok (.ok (.ret ((ws, S₄.exit), k))))

/-- A run of ops, then the results that a call gives for each return: its
other ends, or a return whose results are given, or UB where they are. -/
theorem runFrom_bind_leave {σ β : Type} {x : ExceptT Stuck (StateT σ SetM) (Result (β × Nat))}
    {c : β → StateT σ SetM β}
    {post : Result (β × Nat) → ExceptT Stuck (StateT σ SetM) (Result (β × Nat))}
    (hx : post .fuelExhausted = pure .fuelExhausted)
    (hret : ∀ vs k, post (.ret (vs, k)) = ExceptT.lift (c vs) >>= fun ws => pure (.ret (ws, k)))
    {S : σ} {e : Ev (Except Stuck (Result ((β × σ) × Nat)))} :
    (runFrom (x >>= post) S).run e ↔
      ((runFrom x S).run e ∧ ∀ p, e ≠ .ok (.ok (.ret p))) ∨
      ∃ vs S₃ k, (runFrom x S).run (.ok (.ok (.ret ((vs, S₃), k)))) ∧
        ((∃ r, c vs S₃ (.ub r) ∧ e = .ub r) ∨
          ∃ ws S₄, c vs S₃ (.ok (ws, S₄)) ∧ e = .ok (.ok (.ret ((ws, S₄), k)))) := by
  rw [runFrom_bind_result hx, run_bind]
  constructor
  · rintro (⟨r, hr, h⟩ | ⟨er, hr, rfl⟩ | ⟨u, hr, rfl⟩)
    · match r, hr, h with
      | .fuelExhausted, hr, h =>
        cases (run_pure _ _).1 h
        exact .inl ⟨hr, fun _ h => nomatch h⟩
      | .ret ((vs, S₃), k), hr, h =>
        dsimp only at h
        rw [hret] at h
        refine .inr ⟨vs, S₃, k, hr, ?_⟩
        rcases runFrom_lift_bind.1 h with ⟨ws, S₄, hc, h'⟩ | ⟨r, hc, rfl⟩
        · rw [runFrom_ret] at h'
          exact .inr ⟨ws, S₄, hc, (run_pure _ _).1 h'⟩
        · exact .inl ⟨r, hc, rfl⟩
    · exact .inl ⟨hr, fun _ h => nomatch h⟩
    · exact .inl ⟨hr, fun _ h => nomatch h⟩
  · rintro (⟨h, hne⟩ | ⟨vs, S₃, k, hr, ⟨r, hc, rfl⟩ | ⟨ws, S₄, hc, rfl⟩⟩)
    · match e, h, hne with
      | .ok (.ok .fuelExhausted), h, _ => exact .inl ⟨_, h, rfl⟩
      | .ok (.ok (.ret p)), _, hne => exact absurd rfl (hne p)
      | .ok (.error er), h, _ => exact .inr (.inl ⟨er, h, rfl⟩)
      | .ub r, h, _ => exact .inr (.inr ⟨r, h, rfl⟩)
    · exact .inl ⟨_, hr, by dsimp only; rw [hret]; exact runFrom_lift_bind.2 (.inr ⟨r, hc, rfl⟩)⟩
    · refine .inl ⟨_, hr, ?_⟩
      dsimp only
      rw [hret]
      refine runFrom_lift_bind.2 (.inl ⟨ws, S₄, hc, ?_⟩)
      rw [runFrom_ret]
      rfl

variable {M : Module d} {n : Nat} {g : Func d} {args : List (DVal d)} {body : List (Operation d)}
  {S : Memories Mem unit}

/-- The paths of a call with memory, once its callee is entered, are its
ways to end. -/
theorem Func.memCall_iff {e : Ev (Except Stuck (Result ((List (DVal d) × Memories Mem unit) × Nat)))} :
    (Func.memCall M n g args body S).run e ↔ Func.MemCallPath M n g args body S e := by
  show (runFrom (Func.callBody _ g args body) S).run e ↔ _
  rw [Func.callBody, runFrom_lift_bind]
  constructor
  · rintro (⟨slots, S₁, hs, h⟩ | ⟨r, hr, rfl⟩)
    · rw [runFrom_inFrame] at h
      rcases (SetM.run_map _ _ _).1 h with ⟨a, ha, rfl⟩ | ⟨st, ha, rfl⟩ | ⟨r, ha, rfl⟩
      · rcases runFrom_lift_bind.1 ha with ⟨args', S₂, he, hb⟩ | ⟨_, _, hE⟩
        · rcases (runFrom_bind_leave (by rfl) (by intros; rfl)).1 hb with ⟨hr, hne⟩ | ⟨vs, S₃, k, hr, ⟨_, _, hE⟩ | ⟨ws, S₄, hc, hE⟩⟩
          · match a, hr, hne with
            | .fuelExhausted, hr, hne => exact .body hs he hr hne
            | .ret p, _, hne => exact absurd rfl (hne p)
          · cases hE
          · cases hE
            exact .ret hs he hr hc
        · cases hE
      · rcases runFrom_lift_bind.1 ha with ⟨args', S₂, he, hb⟩ | ⟨_, _, hE⟩
        · rcases (runFrom_bind_leave (by rfl) (by intros; rfl)).1 hb with ⟨hr, hne⟩ | ⟨_, _, _, _, ⟨_, _, hE⟩ | ⟨_, _, _, hE⟩⟩
          · exact .body hs he hr hne
          · cases hE
          · cases hE
        · cases hE
      · rcases runFrom_lift_bind.1 ha with ⟨args', S₂, he, hb⟩ | ⟨r', he, hE⟩
        · rcases (runFrom_bind_leave (by rfl) (by intros; rfl)).1 hb with ⟨hr, hne⟩ | ⟨vs, S₃, k, hr, ⟨r', hc, hE⟩ | ⟨_, _, _, hE⟩⟩
          · exact .body hs he hr hne
          · cases hE
            exact .leaveUB hs he hr hc
          · cases hE
        · cases hE
          exact .enterUB hs he
    · exact .slotUB hr
  · intro h
    cases h with
    | slotUB hr => exact .inr ⟨_, hr, rfl⟩
    | enterUB hs he =>
      refine .inl ⟨_, _, hs, ?_⟩
      rw [runFrom_inFrame]
      exact (SetM.run_map _ _ _).2 (.inr (.inr ⟨_, runFrom_lift_bind.2 (.inr ⟨_, he, rfl⟩), rfl⟩))
    | @body slots S₁ args' S₂ e hs he hr hne =>
      refine .inl ⟨_, _, hs, ?_⟩
      rw [runFrom_inFrame]
      match e, hr, hne with
      | .ok (.ok .fuelExhausted), hr, hne =>
        exact (SetM.run_map _ _ _).2 (.inl ⟨_, runFrom_lift_bind.2 (.inl ⟨args', S₂, he,
          (runFrom_bind_leave (by rfl) (by intros; rfl)).2 (.inl ⟨hr, hne⟩)⟩), rfl⟩)
      | .ok (.ok (.ret p)), _, hne => exact absurd rfl (hne p)
      | .ok (.error er), hr, hne =>
        exact (SetM.run_map _ _ _).2 (.inr (.inl ⟨er, runFrom_lift_bind.2 (.inl ⟨args', S₂, he,
          (runFrom_bind_leave (by rfl) (by intros; rfl)).2 (.inl ⟨hr, hne⟩)⟩), rfl⟩))
      | .ub r, hr, hne =>
        exact (SetM.run_map _ _ _).2 (.inr (.inr ⟨r, runFrom_lift_bind.2 (.inl ⟨args', S₂, he,
          (runFrom_bind_leave (by rfl) (by intros; rfl)).2 (.inl ⟨hr, hne⟩)⟩), rfl⟩))
    | @leaveUB slots S₁ args' S₂ vs S₃ k r hs he hr hc =>
      refine .inl ⟨_, _, hs, ?_⟩
      rw [runFrom_inFrame]
      exact (SetM.run_map _ _ _).2 (.inr (.inr ⟨_, runFrom_lift_bind.2
        (.inl ⟨_, _, he, (runFrom_bind_leave (by rfl) (by intros; rfl)).2 (.inr ⟨_, _, _, hr, .inl ⟨_, hc, rfl⟩⟩)⟩), rfl⟩))
    | @ret slots S₁ args' S₂ vs S₃ k ws S₄ hs he hr hc =>
      refine .inl ⟨_, _, hs, ?_⟩
      rw [runFrom_inFrame]
      exact (SetM.run_map _ _ _).2 (.inl ⟨_, runFrom_lift_bind.2
        (.inl ⟨_, _, he, (runFrom_bind_leave (by rfl) (by intros; rfl)).2 (.inr ⟨_, _, _, hr, .inr ⟨_, _, hc, rfl⟩⟩)⟩), rfl⟩)

/-- The paths of a tail call with memory, once its callee is entered, are
its two ways to end: UB where its callee receives its arguments, from the
memories with the caller's frame left and a fresh one entered; or a path of
its callee's ops on what it receives, from the memories that gives. -/
theorem Func.memTail_iff {e : Ev (Except Stuck (Result ((List (DVal d) × Memories Mem unit) × Nat)))} :
    (Func.memTail M n g args body S).run e ↔
      (∃ r, enterArgs (m := StateT (Memories Mem unit) SetM) g.paramAttrsAll args S.exit.enter
        (.ub r) ∧ e = .ub r) ∨
      ∃ args' S₂, enterArgs (m := StateT (Memories Mem unit) SetM) g.paramAttrsAll args
        S.exit.enter (.ok (args', S₂)) ∧ (Func.memOps M n g (g.bindParams args') body S₂).run e := by
  show (runFrom (Func.tailBody (m := StateT (Memories Mem unit) SetM) _ g args body) S).run e ↔ _
  rw [Func.tailBody, runFrom_inTail, runFrom_lift_bind, or_comm]

/-- With the default hooks at the callee's places, a tail call with memory, once its callee is
entered, is the run of its ops from the memories with the caller's frame
left and a fresh one entered, which the callee keeps. -/
theorem Func.memTail_eq_default {g : Func d} (hg : g.HooksDefaultAt (StateT (Memories Mem unit) SetM))
    (M : Module d) (n : Nat) {args : List (DVal d)} {body : List (Operation d)}
    {genv : Env d} (hen : g.enter args = .ok (body, genv)) (S : Memories Mem unit) :
    Func.memTail M n g args body S = Func.memOps M n g genv body S.exit.enter := by
  show runFrom (Func.tailBody (m := StateT (Memories Mem unit) SetM) _ g args body) S = _
  rw [Func.tailBody_defaults_at hg hen, runFrom_inTail]

end Koan
