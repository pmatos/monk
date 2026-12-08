import Koan.Execution.MemoryCallsAt
import Koan.Execution.MemoryCallPath

/-!
# Runs in a call's frame, with memory

A call, once its callee is entered, runs its callee's ops in a frame of
their own, with what a call does at the places of its callee's signature
around them (`Func.MemCallPath`). A tail call's callee runs its ops with
the caller's frame left and a fresh one entered (ADR-2026-11-09-1553). With
more fuel each is
ahead of the run with less, from the same memories, as the run of its ops
is, and gives back at most the fuel it was given. A run that runs out of
fuel runs out of fuel with fewer steps too.
-/

namespace Koan

open SetM Memory

variable {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem]
  {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d (StateT (Memories Mem unit) SetM)]

/-! # A run in a call's frame -/

/-- A call with memory with `j` more steps of fuel is ahead of the call
with fewer, from the same memories. -/
theorem Func.memCall_ahead (M : Module d) (n j : Nat) (g : Func d) (args : List (DVal d))
    (body : List (Operation d)) (S : Memories Mem unit) :
    Ahead j (Func.memCall M n g args body S) (Func.memCall M (n + j) g args body S) :=
  Ahead.runFrom_callBody (fun g env os S => Func.runOps_memAhead M n j g env os S)
    (fun g env os S => Func.runOps_memLeft_le M n g env os S) S

/-- A call with memory gives back at most the steps of fuel it was
given. -/
theorem Func.memCall_left_le (M : Module d) (n : Nat) (g : Func d) (args : List (DVal d))
    (body : List (Operation d)) (S : Memories Mem unit) :
    LeavesAtMost n (Func.memCall M n g args body S) :=
  LeavesAtMost.runFrom_callBody (fun g env os S => Func.runOps_memLeft_le M n g env os S) S

/-- With the default hooks, a call with memory, once its callee is entered,
is the run of its ops from the memories with a frame entered, each return
leaving it. -/
theorem Func.memCall_eq_default (hd : HooksDefault d (StateT (Memories Mem unit) SetM))
    (M : Module d) (n : Nat) {g : Func d} {args : List (DVal d)} {body : List (Operation d)}
    {genv : Env d} (hen : g.enter args = .ok (body, genv)) (S : Memories Mem unit) :
    Func.memCall M n g args body S =
      Result.mapVal (fun p : List (DVal d) × Memories Mem unit => (p.1, p.2.exit)) <$>
        Func.memOps M n g genv body S.enter := by
  show runFrom (Func.callBody _ g args body) S = _
  rw [Func.callBody_defaults hd hen, runFrom_inFrame]

/-- With the default hooks, a call with memory hits UB only where its
callee's ops do. -/
theorem Func.memCall_ub_default (hd : HooksDefault d (StateT (Memories Mem unit) SetM))
    {M : Module d} {n : Nat} {g : Func d} {args : List (DVal d)} {body : List (Operation d)}
    {genv : Env d} (hen : g.enter args = .ok (body, genv)) {S : Memories Mem unit} {r : String}
    (h : (Func.memCall M n g args body S).run (.ub r)) :
    (Func.memOps M n g genv body S.enter).run (.ub r) := by
  rw [Func.memCall_eq_default hd M n hen] at h
  rcases (SetM.run_map _ _ _).1 h with ⟨_, _, he⟩ | ⟨_, _, he⟩ | ⟨_, hu, he⟩
  · cases he
  · cases he
  · cases he
    exact hu

/-- With the default hooks, a call with memory returns what its callee's
ops return. -/
theorem Func.memCall_ret_default (hd : HooksDefault d (StateT (Memories Mem unit) SetM))
    {M : Module d} {n : Nat} {g : Func d} {args : List (DVal d)} {body : List (Operation d)}
    {genv : Env d} (hen : g.enter args = .ok (body, genv)) {S : Memories Mem unit}
    {vs : List (DVal d)} {S' : Memories Mem unit} {k : Nat}
    (h : (Func.memCall M n g args body S).run (.ok (.ok (.ret ((vs, S'), k))))) :
    ∃ T, (Func.memOps M n g genv body S.enter).run (.ok (.ok (.ret ((vs, T), k)))) := by
  rw [Func.memCall_eq_default hd M n hen] at h
  rcases (SetM.run_map _ _ _).1 h with ⟨a, ha, he⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩
  · match a, ha, he with
    | .ret ((_, T), _), ha, he =>
      cases he
      exact ⟨T, ha⟩
    | .fuelExhausted, _, he => cases he
  · cases he
  · cases he

/-- A tail call's callee is the run of its ops from the memories with the
caller's frame left and a fresh one entered, each return leaving the
callee's frame and entering an empty one. -/
theorem Func.memTail_eq (M : Module d) (n : Nat) (g : Func d) (genv : Env d)
    (body : List (Operation d)) (S : Memories Mem unit) :
    Func.memTail M n g genv body S =
      Result.mapVal (fun p : List (DVal d) × Memories Mem unit => (p.1, p.2.exit.enter)) <$>
        Func.memOps M n g genv body S.exit.enter :=
  runFrom_inTail _ S

/-- A tail call's callee with `j` more steps of fuel is ahead of the one
with fewer, from the same memories. -/
theorem Func.memTail_ahead (M : Module d) (n j : Nat) (g : Func d) (genv : Env d)
    (body : List (Operation d)) (S : Memories Mem unit) :
    Ahead j (Func.memTail M n g genv body S) (Func.memTail M (n + j) g genv body S) := by
  rw [Func.memTail_eq, Func.memTail_eq]
  exact (Func.runOps_memAhead M n j g genv body S.exit.enter).mapVal _

/-- A tail call's callee gives back at most the steps of fuel it was
given. -/
theorem Func.memTail_left_le (M : Module d) (n : Nat) (g : Func d) (genv : Env d)
    (body : List (Operation d)) (S : Memories Mem unit) :
    LeavesAtMost n (Func.memTail M n g genv body S) := by
  rw [Func.memTail_eq]
  exact (Func.runOps_memLeft_le M n g genv body S.exit.enter).mapVal _

/-- A tail call's callee hits UB only where its ops hit UB, from the
memories with the caller's frame left and a fresh one entered. -/
theorem Func.memTail_ub {M : Module d} {n : Nat} {g : Func d} {genv : Env d}
    {body : List (Operation d)} {S : Memories Mem unit} {r : String}
    (h : (Func.memTail M n g genv body S).run (.ub r)) :
    (Func.memOps M n g genv body S.exit.enter).run (.ub r) := by
  rw [Func.memTail_eq] at h
  rcases (SetM.run_map _ _ _).1 h with ⟨_, _, he⟩ | ⟨_, _, he⟩ | ⟨_, hu, he⟩
  · cases he
  · cases he
  · cases he
    exact hu

/-- A tail call's callee returns what its ops return, from the memories
with the caller's frame left and a fresh one entered. -/
theorem Func.memTail_ret {M : Module d} {n : Nat} {g : Func d} {genv : Env d}
    {body : List (Operation d)} {S : Memories Mem unit} {vs : List (DVal d)}
    {S' : Memories Mem unit} {k : Nat}
    (h : (Func.memTail M n g genv body S).run (.ok (.ok (.ret ((vs, S'), k))))) :
    ∃ T, (Func.memOps M n g genv body S.exit.enter).run (.ok (.ok (.ret ((vs, T), k)))) := by
  rw [Func.memTail_eq] at h
  rcases (SetM.run_map _ _ _).1 h with ⟨a, ha, he⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩
  · match a, ha, he with
    | .ret ((_, T), _), ha, he =>
      cases he
      exact ⟨T, ha⟩
    | .fuelExhausted, _, he => cases he
  · cases he
  · cases he

/-- A run with memory that runs out of fuel with `j` more steps runs out of
fuel with fewer, from the same memories: it takes the same path, and runs
out sooner. -/
theorem Func.memOps_exhausted_down (M : Module d) (n : Nat) :
    ∀ (j : Nat) (f : Func d) (env : Env d) (os : List (Operation d)) (S : Memories Mem unit),
      (Func.memOps M (n + j) f env os S).run (.ok (.ok .fuelExhausted)) →
      (Func.memOps M n f env os S).run (.ok (.ok .fuelExhausted)) := by
  have hne : Ev.NotStuck (.ok (.ok .fuelExhausted) :
      Ev (Except Stuck (Result ((List (DVal d) × Memories Mem unit) × Nat)))) :=
    fun _ h => nomatch h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro j f env os S h
    match n, os with
    | 0, _ => exact Func.run_memOps_zero.2 rfl
    | k + 1, [] => rw [Nat.add_right_comm] at h; exact absurd h (Func.run_memOps_nil hne)
    | k + 1, o :: os =>
      rw [Nat.add_right_comm] at h
      refine (Func.memStepPath_iff hne).2 ?_
      have exhCall : ∀ {k' : Nat} {g : Func d} {cargs : List (DVal d)} {body : List (Operation d)}
          {S₁ : Memories Mem unit}, k' ≤ k → (Func.memCall M (k' + j) g cargs body S₁).run
          (.ok (.ok .fuelExhausted)) →
            (Func.memCall M k' g cargs body S₁).run (.ok (.ok .fuelExhausted)) :=
        fun hk' hx => by
          cases Func.memCall_iff.1 hx with
          | body hs he hr hne =>
            exact Func.memCall_iff.2 (.body hs he (ih _ (Nat.lt_succ_of_le hk') j _ _ _ _ hr) hne)
      have exhTail : ∀ {k' : Nat} {g : Func d} {genv : Env d} {body : List (Operation d)}
          {S₁ : Memories Mem unit}, k' ≤ k → (Func.memTail M (k' + j) g genv body S₁).run
          (.ok (.ok .fuelExhausted)) →
            (Func.memTail M k' g genv body S₁).run (.ok (.ok .fuelExhausted)) :=
        fun hk' hx => by
          rw [Func.memTail_eq] at hx ⊢
          rcases (SetM.run_map _ _ _).1 hx with ⟨r, hr, he⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩
          · match r, hr, he with
            | .fuelExhausted, hr, _ =>
              exact (SetM.run_map _ _ _).2 (.inl ⟨_, ih _ (Nat.lt_succ_of_le hk') j _ _ _ _ hr, rfl⟩)
            | .ret _, _, he => cases he
          · cases he
          · cases he
      cases (Func.memStepPath_iff hne).1 h with
      | goto hreg hargs hT hos hx hj h hc =>
        exact .goto hreg hargs hT hos hx hj (ih k (Nat.lt_succ_self k) j _ _ _ _ h) hc
      | tail hreg hargs hT hos ht hg hgr hen hx =>
        rcases ht.down with ⟨n'', rfl, ht'⟩ | ⟨rfl, hpc, hs⟩
        · exact .tail hreg hargs hT hos ht' hg hgr hen (exhTail ht'.le.1 hx)
        · exact .tailPickExh hreg hargs hT hos hpc hs rfl
      | tailPickExh hreg hargs hT hos hc hs hn =>
        exact .tailPickExh hreg hargs hT hos hc hs (by omega)
      | denote hreg hargs hT hc hx hlen h =>
        exact .denote hreg hargs hT hc hx hlen (ih k (Nat.lt_succ_self k) j _ _ _ _ h)
      | callExh hreg hargs hT hc hg hen hx =>
        rcases hc.down with ⟨n'', rfl, hc'⟩ | ⟨rfl, hpc, hs⟩
        · exact .callExh hreg hargs hT hc' hg hen (exhCall hc'.le.1 hx)
        · exact .pickExh hreg hargs hT hpc hs rfl
      | callRet hreg hargs hT hc hg hen hx hty hlen h =>
        rename_i vs S' kk
        rcases hc.down with ⟨n'', rfl, hc'⟩ | ⟨rfl, hpc, hs⟩
        · have hle := Func.memCall_left_le M (n'' + j) _ _ _ _ _ _ hx
          have hn'' := hc'.le.1
          rcases (Func.memCall_ahead M n'' j _ _ _ _).down_ret _ kk hx with ⟨hj, hx'⟩ | hx'
          · have hle' : kk - j ≤ n'' := by omega
            have hmin : min kk (n'' + j) = (kk - j) + j := by omega
            rw [hmin] at h
            have h' := ih (kk - j) (Nat.lt_succ_of_le (Nat.le_trans hle' hn'')) j _ _ _ _ h
            refine .callRet hreg hargs hT hc' hg hen hx' hty hlen ?_
            rwa [Nat.min_eq_left hle']
          · exact .callExh hreg hargs hT hc' hg hen hx'
        · exact .pickExh hreg hargs hT hpc hs rfl
      | pickExh hreg hargs hT hc hs hn => exact .pickExh hreg hargs hT hc hs (by omega)

/-- A call with memory that runs out of fuel with `j` more steps runs out
of fuel with fewer, from the same memories. -/
theorem Func.memCall_exhausted_down {M : Module d} {n j : Nat} {g : Func d} {args : List (DVal d)}
    {body : List (Operation d)} {S : Memories Mem unit}
    (h : (Func.memCall M (n + j) g args body S).run (.ok (.ok .fuelExhausted))) :
    (Func.memCall M n g args body S).run (.ok (.ok .fuelExhausted)) := by
  cases Func.memCall_iff.1 h with
  | body hs he hr hne => exact Func.memCall_iff.2 (.body hs he (Func.memOps_exhausted_down M n j _ _ _ _ hr) hne)

end Koan
