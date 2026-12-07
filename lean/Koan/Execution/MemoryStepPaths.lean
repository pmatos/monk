import Koan.Execution.MemoryStepWays

/-!
# A run of ops with memory, one step at a time

The ways in which a path of a run of ops with memory goes on from its first
op (`Koan.Execution.MemoryStepWays`) are the paths of the run, when they do
not end stuck: each path takes one, and each is a path.
-/

namespace Koan

open SetM Memory

variable {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem]

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d (StateT (Memories Mem unit) SetM)]

/-- A path of a run of ops with memory that is not stuck, from `S`, is a
path that the first op goes on by, and every such path is a path of the
run. -/
theorem Func.memStepPath_iff {M : Module d} {n : Nat} {f : Func d} {env : Env d}
    {o : Operation d} {os : List (Operation d)} {S : Memories Mem unit}
    {e : Ev (Except Stuck (Result ((List (DVal d) × Memories Mem unit) × Nat)))}
    (hne : Ev.NotStuck e) :
    (Func.memOps M (n + 1) f env (o :: os) S).run e ↔ Func.MemStepPath M n f env o os S e := by
  constructor
  · intro h
    simp only [Func.memOps, Func.runOps] at h
    split at h
    · obtain ⟨_, h, _⟩ := (runFrom_liftExcept_bind hne).1 h
      cases h
    rename_i hreg
    have hreg' : o.ownsCoreRegion = false := by simpa using hreg
    obtain ⟨args, hargs, h⟩ := (runFrom_liftExcept_bind hne).1 h
    split at h
    · rename_i hT
      split at h
      · obtain ⟨_, h, _⟩ := (runFrom_liftExcept_bind hne).1 h
        cases h
      rename_i hos
      have hos' : os = [] := by simpa using hos
      split at h
      · rename_i hc
        rcases runFrom_lift_bind.1 h with ⟨x, S', hx, h⟩ | ⟨r, hr, rfl⟩
        · cases x with
          | ret =>
            dsimp only at h
            split at h
            · rw [runFrom_ret] at h
              cases (run_pure _ _).1 h
              exact .ret hreg' hargs hT hos' hx (by assumption) hc
            · rw [runFrom_stuck] at h; exact absurd ((run_liftExcept _ _).1 h) (hne _)
          | goto i =>
            dsimp only at h
            obtain ⟨⟨b, env₁⟩, hj, h⟩ := (runFrom_liftExcept_bind hne).1 h
            exact .goto hreg' hargs hT hos' hx hj h hc
        · exact .exitUB hreg' hargs hT hos' hr hc
      · rename_i s hc
        split at h
        · rename_i g hg
          split at h
          · rename_i hgr
            obtain ⟨⟨body, genv⟩, hen, h⟩ := (runFrom_liftExcept_bind hne).1 h
            exact .tail hreg' hargs hT hos' (.fixed hc) hg hgr hen h
          · rw [runFrom_stuck] at h; exact absurd ((run_liftExcept _ _).1 h) (hne _)
        · rw [runFrom_stuck] at h; exact absurd ((run_liftExcept _ _).1 h) (hne _)
      · rename_i hc
        rcases runFrom_lift_bind.1 h with ⟨s, S₁, hs, h⟩ | ⟨r, hr, rfl⟩
        · cases n with
          | zero =>
            dsimp only at h
            rw [runFrom_exhausted] at h
            cases (run_pure _ _).1 h
            exact .tailPickExh hreg' hargs hT hos' hc hs rfl
          | succ n =>
            dsimp only at h
            split at h
            · rename_i g hg
              split at h
              · rename_i hgr
                obtain ⟨⟨body, genv⟩, hen, h⟩ := (runFrom_liftExcept_bind hne).1 h
                exact .tail hreg' hargs hT hos' (.picked hc hs) hg hgr hen h
              · rw [runFrom_stuck] at h; exact absurd ((run_liftExcept _ _).1 h) (hne _)
            · rw [runFrom_stuck] at h; exact absurd ((run_liftExcept _ _).1 h) (hne _)
        · exact .tailPickUB hreg' hargs hT hos' hc hr
    · rename_i hT
      have hT' : isTerminator o.op = false := by simpa using hT
      split at h
      · rename_i hc
        rcases runFrom_lift_bind.1 h with ⟨rs, S', hrs, h⟩ | ⟨r, hr, rfl⟩
        · obtain ⟨env₁, hb, h⟩ := (runFrom_liftExcept_bind hne).1 h
          simp only [Env.bind] at hb
          split at hb
          · cases hb
            exact .denote hreg' hargs hT' hc hrs (by assumption) h
          · cases hb
        · exact .denoteUB hreg' hargs hT' hc hr
      · rename_i s hc
        split at h
        · rename_i g hg
          obtain ⟨⟨body, genv⟩, hen, h⟩ := (Func.callWith_bind_runFrom hne).1 h
          rcases (runFrom_bindRun (by rfl) hne).1 h with ⟨vs, S', k, hr, h⟩ | ⟨hr, rfl⟩ | ⟨u, hu, rfl⟩
          · dsimp only at h
            split at h
            · obtain ⟨env₁, hb, h⟩ := (runFrom_liftExcept_bind hne).1 h
              simp only [Env.bind] at hb
              split at hb
              · cases hb
                exact .callRet hreg' hargs hT' (.fixed hc) hg hen hr (by assumption) (by assumption) h
              · cases hb
            · rw [runFrom_stuck] at h
              exact absurd ((run_liftExcept _ _).1 h) (hne _)
          · exact .callExh hreg' hargs hT' (.fixed hc) hg hen hr
          · exact .callUB hreg' hargs hT' (.fixed hc) hg hen hu
        · rename_i hg
          split at h
          · rename_i hd
            rcases runFrom_lift_bind.1 h with ⟨_, _, hvs, _⟩ | ⟨r, hr, rfl⟩
            · cases (extCall_stateT_setM _ _ _ _ _).1 hvs
            · cases (extCall_stateT_setM _ _ _ _ _).1 hr
              exact .extUB hreg' hargs hT' (.fixed hc) hg hd
          · rw [runFrom_stuck] at h
            exact absurd ((run_liftExcept _ _).1 h) (hne _)
      · rename_i hc
        rcases runFrom_lift_bind.1 h with ⟨s, S₁, hs, h⟩ | ⟨r, hr, rfl⟩
        · cases n with
          | zero =>
            dsimp only at h
            rw [runFrom_exhausted] at h
            cases (run_pure _ _).1 h
            exact .pickExh hreg' hargs hT' hc hs rfl
          | succ n =>
            dsimp only at h
            split at h
            · rename_i g hg
              obtain ⟨⟨body, genv⟩, hen, h⟩ := (Func.callWith_bind_runFrom hne).1 h
              rcases (runFrom_bindRun (by rfl) hne).1 h with ⟨vs, S', k, hr, h⟩ | ⟨hr, rfl⟩ | ⟨u, hu, rfl⟩
              · dsimp only at h
                split at h
                · obtain ⟨env₁, hb, h⟩ := (runFrom_liftExcept_bind hne).1 h
                  simp only [Env.bind] at hb
                  split at hb
                  · cases hb
                    exact .callRet hreg' hargs hT' (.picked hc hs) hg hen hr (by assumption) (by assumption) h
                  · cases hb
                · rw [runFrom_stuck] at h
                  exact absurd ((run_liftExcept _ _).1 h) (hne _)
              · exact .callExh hreg' hargs hT' (.picked hc hs) hg hen hr
              · exact .callUB hreg' hargs hT' (.picked hc hs) hg hen hu
            · rename_i hg
              split at h
              · rename_i hd
                rcases runFrom_lift_bind.1 h with ⟨_, _, hvs, _⟩ | ⟨r, hr, rfl⟩
                · cases (extCall_stateT_setM _ _ _ _ _).1 hvs
                · cases (extCall_stateT_setM _ _ _ _ _).1 hr
                  exact .extUB hreg' hargs hT' (.picked hc hs) hg hd
              · rw [runFrom_stuck] at h
                exact absurd ((run_liftExcept _ _).1 h) (hne _)
        · exact .pickUB hreg' hargs hT' hc hr
  · intro h
    simp only [Func.memOps, Func.runOps]
    cases h with
    | exitUB hreg hargs hT hos hx hc =>
      rw [ite_eq_right (by simp [hreg])]
      refine (runFrom_liftExcept_bind hne).2 ⟨_, hargs, ?_⟩
      rw [ite_eq_left hT, ite_eq_right (by simp [hos])]
      simp only [hc]
      exact runFrom_lift_bind.2 (.inr ⟨_, hx, rfl⟩)
    | ret hreg hargs hT hos hx hs hc =>
      rw [ite_eq_right (by simp [hreg])]
      refine (runFrom_liftExcept_bind hne).2 ⟨_, hargs, ?_⟩
      rw [ite_eq_left hT, ite_eq_right (by simp [hos])]
      simp only [hc]
      refine runFrom_lift_bind.2 (.inl ⟨_, _, hx, ?_⟩)
      dsimp only
      rw [ite_eq_left hs, runFrom_ret]
      exact (run_pure _ _).2 rfl
    | goto hreg hargs hT hos hx hj h hc =>
      rw [ite_eq_right (by simp [hreg])]
      refine (runFrom_liftExcept_bind hne).2 ⟨_, hargs, ?_⟩
      rw [ite_eq_left hT, ite_eq_right (by simp [hos])]
      simp only [hc]
      exact runFrom_lift_bind.2 (.inl ⟨_, _, hx, (runFrom_liftExcept_bind hne).2 ⟨_, hj, h⟩⟩)
    | tail hreg hargs hT hos ht hg hgr hen h =>
      rw [ite_eq_right (by simp [hreg])]
      refine (runFrom_liftExcept_bind hne).2 ⟨_, hargs, ?_⟩
      rw [ite_eq_left hT, ite_eq_right (by simp [hos])]
      cases ht with
      | fixed hc =>
        simp only [hc, hg]
        rw [ite_eq_left hgr]
        exact (runFrom_liftExcept_bind hne).2 ⟨_, hen, h⟩
      | picked hc hs =>
        simp only [hc]
        refine runFrom_lift_bind.2 (.inl ⟨_, _, hs, ?_⟩)
        simp only [hg]
        rw [ite_eq_left hgr]
        exact (runFrom_liftExcept_bind hne).2 ⟨_, hen, h⟩
    | tailPickUB hreg hargs hT hos hc hx =>
      rw [ite_eq_right (by simp [hreg])]
      refine (runFrom_liftExcept_bind hne).2 ⟨_, hargs, ?_⟩
      rw [ite_eq_left hT, ite_eq_right (by simp [hos])]
      simp only [hc]
      exact runFrom_lift_bind.2 (.inr ⟨_, hx, rfl⟩)
    | tailPickExh hreg hargs hT hos hc hs hn =>
      subst hn
      rw [ite_eq_right (by simp [hreg])]
      refine (runFrom_liftExcept_bind hne).2 ⟨_, hargs, ?_⟩
      rw [ite_eq_left hT, ite_eq_right (by simp [hos])]
      simp only [hc]
      refine runFrom_lift_bind.2 (.inl ⟨_, _, hs, ?_⟩)
      rw [runFrom_exhausted]
      exact (run_pure _ _).2 rfl
    | denoteUB hreg hargs hT hc hx =>
      rw [ite_eq_right (by simp [hreg])]
      refine (runFrom_liftExcept_bind hne).2 ⟨_, hargs, ?_⟩
      rw [ite_eq_right (by simp [hT])]
      simp only [hc]
      exact runFrom_lift_bind.2 (.inr ⟨_, hx, rfl⟩)
    | denote hreg hargs hT hc hx hlen h =>
      rw [ite_eq_right (by simp [hreg])]
      refine (runFrom_liftExcept_bind hne).2 ⟨_, hargs, ?_⟩
      rw [ite_eq_right (by simp [hT])]
      simp only [hc]
      exact runFrom_lift_bind.2
        (.inl ⟨_, _, hx, (runFrom_liftExcept_bind hne).2 ⟨_, Env.bind_ok _ _ hlen, h⟩⟩)
    | callUB hreg hargs hT hc hg hen hx =>
      rw [ite_eq_right (by simp [hreg])]
      refine (runFrom_liftExcept_bind hne).2 ⟨_, hargs, ?_⟩
      rw [ite_eq_right (by simp [hT])]
      cases hc with
      | fixed hc =>
        simp only [hc, hg]
        exact (Func.callWith_bind_runFrom hne).2 ⟨_, hen,
          (runFrom_bindRun (by rfl) hne).2 (.inr (.inr ⟨_, hx, rfl⟩))⟩
      | picked hc hs =>
        simp only [hc]
        refine runFrom_lift_bind.2 (.inl ⟨_, _, hs, ?_⟩)
        simp only [hg]
        exact (Func.callWith_bind_runFrom hne).2 ⟨_, hen,
          (runFrom_bindRun (by rfl) hne).2 (.inr (.inr ⟨_, hx, rfl⟩))⟩
    | callExh hreg hargs hT hc hg hen hx =>
      rw [ite_eq_right (by simp [hreg])]
      refine (runFrom_liftExcept_bind hne).2 ⟨_, hargs, ?_⟩
      rw [ite_eq_right (by simp [hT])]
      cases hc with
      | fixed hc =>
        simp only [hc, hg]
        exact (Func.callWith_bind_runFrom hne).2 ⟨_, hen,
          (runFrom_bindRun (by rfl) hne).2 (.inr (.inl ⟨hx, rfl⟩))⟩
      | picked hc hs =>
        simp only [hc]
        refine runFrom_lift_bind.2 (.inl ⟨_, _, hs, ?_⟩)
        simp only [hg]
        exact (Func.callWith_bind_runFrom hne).2 ⟨_, hen,
          (runFrom_bindRun (by rfl) hne).2 (.inr (.inl ⟨hx, rfl⟩))⟩
    | callRet hreg hargs hT hc hg hen hx hty hlen h =>
      rw [ite_eq_right (by simp [hreg])]
      refine (runFrom_liftExcept_bind hne).2 ⟨_, hargs, ?_⟩
      rw [ite_eq_right (by simp [hT])]
      cases hc with
      | fixed hc =>
        simp only [hc, hg]
        refine (Func.callWith_bind_runFrom hne).2 ⟨_, hen,
          (runFrom_bindRun (by rfl) hne).2 (.inl ⟨_, _, _, hx, ?_⟩)⟩
        dsimp only
        rw [ite_eq_left hty]
        exact (runFrom_liftExcept_bind hne).2 ⟨_, Env.bind_ok _ _ hlen, h⟩
      | picked hc hs =>
        simp only [hc]
        refine runFrom_lift_bind.2 (.inl ⟨_, _, hs, ?_⟩)
        simp only [hg]
        refine (Func.callWith_bind_runFrom hne).2 ⟨_, hen,
          (runFrom_bindRun (by rfl) hne).2 (.inl ⟨_, _, _, hx, ?_⟩)⟩
        dsimp only
        rw [ite_eq_left hty]
        exact (runFrom_liftExcept_bind hne).2 ⟨_, Env.bind_ok _ _ hlen, h⟩
    | extUB hreg hargs hT hc hg hd =>
      rw [ite_eq_right (by simp [hreg])]
      refine (runFrom_liftExcept_bind hne).2 ⟨_, hargs, ?_⟩
      rw [ite_eq_right (by simp [hT])]
      cases hc with
      | fixed hc =>
        simp only [hc, hg]
        simp only [hd, ↓reduceIte]
        exact runFrom_lift_bind.2 (.inr ⟨_, (extCall_stateT_setM _ _ _ _ _).2 rfl, rfl⟩)
      | picked hc hs =>
        simp only [hc]
        refine runFrom_lift_bind.2 (.inl ⟨_, _, hs, ?_⟩)
        simp only [hg, hd, ↓reduceIte]
        exact runFrom_lift_bind.2 (.inr ⟨_, (extCall_stateT_setM _ _ _ _ _).2 rfl, rfl⟩)
    | pickUB hreg hargs hT hc hx =>
      rw [ite_eq_right (by simp [hreg])]
      refine (runFrom_liftExcept_bind hne).2 ⟨_, hargs, ?_⟩
      rw [ite_eq_right (by simp [hT])]
      simp only [hc]
      exact runFrom_lift_bind.2 (.inr ⟨_, hx, rfl⟩)
    | pickExh hreg hargs hT hc hs hn =>
      subst hn
      rw [ite_eq_right (by simp [hreg])]
      refine (runFrom_liftExcept_bind hne).2 ⟨_, hargs, ?_⟩
      rw [ite_eq_right (by simp [hT])]
      simp only [hc]
      refine runFrom_lift_bind.2 (.inl ⟨_, _, hs, ?_⟩)
      rw [runFrom_exhausted]
      exact (run_pure _ _).2 rfl

end Koan
