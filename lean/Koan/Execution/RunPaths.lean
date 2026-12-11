import Koan.Execution.StepPath

/-!
# A run of ops and the ways a step goes on

A run of ops with fuel left and an op to run has exactly the paths that
the ways of the previous section give (`Func.StepPath`), stuck paths
aside. A run with no fuel runs out of fuel, and a block with no op left
is stuck.
-/

namespace Koan

open SetM

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d SetM]

/-- A path of a run of ops that is not stuck is a path that the first op
goes on by, and every such path is a path of the run. -/
theorem Func.stepPath_iff {M : Module d} {n : Nat} {f : Func d} {env : Env d} {o : Operation d}
    {os : List (Operation d)} {e : Ev (Except Stuck (Result (List (DVal d) × Nat)))}
    (hne : Ev.NotStuck e) :
    (Func.runOps (m := SetM) M (n + 1) f env (o :: os)).run e ↔ Func.StepPath M n f env o os e := by
  constructor
  · intro h
    simp only [Func.runOps] at h
    split at h
    · obtain ⟨_, h, _⟩ := (run_liftExcept_bind hne).1 h
      cases h
    rename_i hreg
    have hreg' : o.ownsCoreRegion = false := by simpa using hreg
    obtain ⟨args, hargs, h⟩ := (run_liftExcept_bind hne).1 h
    split at h
    · rename_i hT
      split at h
      · obtain ⟨_, h, _⟩ := (run_liftExcept_bind hne).1 h
        cases h
      rename_i hos
      have hos' : os = [] := by simpa using hos
      split at h
      · rename_i hc
        rcases run_lift_bind.1 h with ⟨x, hx, h⟩ | ⟨r, hr, rfl⟩
        · cases x with
          | ret =>
            dsimp only at h
            split at h
            · cases (run_pure _ _).1 h
              exact .ret hreg' hargs hT hos' hx (by assumption) hc
            · exact absurd ((run_liftExcept _ _).1 h) (hne _)
          | goto i =>
            dsimp only at h
            obtain ⟨⟨b, env₁⟩, hj, h⟩ := (run_liftExcept_bind hne).1 h
            exact .goto hreg' hargs hT hos' hx hj h hc
        · exact .exitUB hreg' hargs hT hos' hr hc
      · rename_i s hc
        split at h
        · rename_i g hg
          split at h
          · rename_i hgr
            obtain ⟨⟨body, genv⟩, hen, h⟩ := (run_liftExcept_bind hne).1 h
            exact .tail hreg' hargs hT hos' (.fixed hc) hg hgr hen h
          · exact absurd ((run_liftExcept _ _).1 h) (hne _)
        · exact absurd ((run_liftExcept _ _).1 h) (hne _)
      · rename_i hc
        rcases run_lift_bind.1 h with ⟨s, hs, h⟩ | ⟨r, hr, rfl⟩
        · cases n with
          | zero =>
            dsimp only at h
            cases (run_pure _ _).1 h
            exact .tailPickExh hreg' hargs hT hos' hc hs rfl
          | succ n =>
            dsimp only at h
            split at h
            · rename_i g hg
              split at h
              · rename_i hgr
                obtain ⟨⟨body, genv⟩, hen, h⟩ := (run_liftExcept_bind hne).1 h
                exact .tail hreg' hargs hT hos' (.picked hc hs) hg hgr hen h
              · exact absurd ((run_liftExcept _ _).1 h) (hne _)
            · exact absurd ((run_liftExcept _ _).1 h) (hne _)
        · exact .tailPickUB hreg' hargs hT hos' hc hr
    · rename_i hT
      have hT' : isTerminator o.op = false := by simpa using hT
      split at h
      · rename_i hc
        rcases run_lift_bind.1 h with ⟨rs, hrs, h⟩ | ⟨r, hr, rfl⟩
        · obtain ⟨env₁, hb, h⟩ := (run_liftExcept_bind hne).1 h
          simp only [Env.bind] at hb
          split at hb
          · cases hb
            exact .denote hreg' hargs hT' hc hrs (by assumption) h
          · cases hb
        · exact .denoteUB hreg' hargs hT' hc hr
      · rename_i s hc
        split at h
        · rename_i g hg
          obtain ⟨⟨body, genv⟩, hen, h⟩ := (Func.callWith_bind_run hne).1 h
          rcases (run_bind _ _ _).1 h with ⟨r, hr, h⟩ | ⟨st, hst, rfl⟩ | ⟨u, hu, rfl⟩
          · match r, hr, h with
            | .fuelExhausted, hr, h =>
              cases (run_pure _ _).1 h
              exact .callExh hreg' hargs hT' (.fixed hc) hg hen hr
            | .ret (vs, k), hr, h =>
              dsimp only at h
              split at h
              · obtain ⟨env₁, hb, h⟩ := (run_liftExcept_bind hne).1 h
                simp only [Env.bind] at hb
                split at hb
                · cases hb
                  exact .callRet hreg' hargs hT' (.fixed hc) hg hen hr (by assumption) (by assumption) h
                · cases hb
              · exact absurd ((run_liftExcept _ _).1 h) (hne _)
          · exact absurd rfl (hne st)
          · exact .callUB hreg' hargs hT' (.fixed hc) hg hen hu
        · rename_i hg
          split at h
          · rename_i hd
            rcases run_lift_bind.1 h with ⟨_, hvs, _⟩ | ⟨r, hr, rfl⟩
            · cases hvs
            · cases hr
              exact .extUB hreg' hargs hT' (.fixed hc) hg hd
          · exact absurd ((run_liftExcept _ _).1 h) (hne _)
      · rename_i hc
        rcases run_lift_bind.1 h with ⟨s, hs, h⟩ | ⟨r, hr, rfl⟩
        · cases n with
          | zero =>
            dsimp only at h
            cases (run_pure _ _).1 h
            exact .pickExh hreg' hargs hT' hc hs rfl
          | succ n =>
            dsimp only at h
            split at h
            · rename_i g hg
              obtain ⟨⟨body, genv⟩, hen, h⟩ := (Func.callWith_bind_run hne).1 h
              rcases (run_bind _ _ _).1 h with ⟨r, hr, h⟩ | ⟨st, hst, rfl⟩ | ⟨u, hu, rfl⟩
              · match r, hr, h with
                | .fuelExhausted, hr, h =>
                  cases (run_pure _ _).1 h
                  exact .callExh hreg' hargs hT' (.picked hc hs) hg hen hr
                | .ret (vs, k), hr, h =>
                  dsimp only at h
                  split at h
                  · obtain ⟨env₁, hb, h⟩ := (run_liftExcept_bind hne).1 h
                    simp only [Env.bind] at hb
                    split at hb
                    · cases hb
                      exact .callRet hreg' hargs hT' (.picked hc hs) hg hen hr (by assumption) (by assumption)
                        h
                    · cases hb
                  · exact absurd ((run_liftExcept _ _).1 h) (hne _)
              · exact absurd rfl (hne st)
              · exact .callUB hreg' hargs hT' (.picked hc hs) hg hen hu
            · rename_i hg
              split at h
              · rename_i hd
                rcases run_lift_bind.1 h with ⟨_, hvs, _⟩ | ⟨r, hr, rfl⟩
                · cases hvs
                · cases hr
                  exact .extUB hreg' hargs hT' (.picked hc hs) hg hd
              · exact absurd ((run_liftExcept _ _).1 h) (hne _)
        · exact .pickUB hreg' hargs hT' hc hr
  · intro h
    simp only [Func.runOps]
    cases h with
    | exitUB hreg hargs hT hos hx hc =>
      rw [ite_eq_right (by simp [hreg])]
      refine (run_liftExcept_bind hne).2 ⟨_, hargs, ?_⟩
      rw [ite_eq_left hT, ite_eq_right (by simp [hos])]
      simp only [hc]
      exact run_lift_bind.2 (.inr ⟨_, hx, rfl⟩)
    | ret hreg hargs hT hos hx hs hc =>
      rw [ite_eq_right (by simp [hreg])]
      refine (run_liftExcept_bind hne).2 ⟨_, hargs, ?_⟩
      rw [ite_eq_left hT, ite_eq_right (by simp [hos])]
      simp only [hc]
      refine run_lift_bind.2 (.inl ⟨_, hx, ?_⟩)
      dsimp only
      rw [ite_eq_left hs]
      exact (run_pure _ _).2 rfl
    | goto hreg hargs hT hos hx hj h hc =>
      rw [ite_eq_right (by simp [hreg])]
      refine (run_liftExcept_bind hne).2 ⟨_, hargs, ?_⟩
      rw [ite_eq_left hT, ite_eq_right (by simp [hos])]
      simp only [hc]
      exact run_lift_bind.2 (.inl ⟨_, hx, (run_liftExcept_bind hne).2 ⟨_, hj, h⟩⟩)
    | tail hreg hargs hT hos ht hg hgr hen h =>
      rw [ite_eq_right (by simp [hreg])]
      refine (run_liftExcept_bind hne).2 ⟨_, hargs, ?_⟩
      rw [ite_eq_left hT, ite_eq_right (by simp [hos])]
      cases ht with
      | fixed hc =>
        simp only [hc, hg]
        rw [ite_eq_left hgr]
        refine (run_liftExcept_bind hne).2 ⟨_, hen, ?_⟩
        exact h
      | picked hc hs =>
        simp only [hc]
        refine run_lift_bind.2 (.inl ⟨_, hs, ?_⟩)
        simp only [hg]
        rw [ite_eq_left hgr]
        refine (run_liftExcept_bind hne).2 ⟨_, hen, ?_⟩
        exact h
    | tailPickUB hreg hargs hT hos hc hx =>
      rw [ite_eq_right (by simp [hreg])]
      refine (run_liftExcept_bind hne).2 ⟨_, hargs, ?_⟩
      rw [ite_eq_left hT, ite_eq_right (by simp [hos])]
      simp only [hc]
      exact run_lift_bind.2 (.inr ⟨_, hx, rfl⟩)
    | tailPickExh hreg hargs hT hos hc hs hn =>
      subst hn
      rw [ite_eq_right (by simp [hreg])]
      refine (run_liftExcept_bind hne).2 ⟨_, hargs, ?_⟩
      rw [ite_eq_left hT, ite_eq_right (by simp [hos])]
      simp only [hc]
      exact run_lift_bind.2 (.inl ⟨_, hs, (run_pure _ _).2 rfl⟩)
    | denoteUB hreg hargs hT hc hx =>
      rw [ite_eq_right (by simp [hreg])]
      refine (run_liftExcept_bind hne).2 ⟨_, hargs, ?_⟩
      rw [ite_eq_right (by simp [hT])]
      simp only [hc]
      exact run_lift_bind.2 (.inr ⟨_, hx, rfl⟩)
    | pickExh hreg hargs hT hc hs hn =>
      subst hn
      rw [ite_eq_right (by simp [hreg])]
      refine (run_liftExcept_bind hne).2 ⟨_, hargs, ?_⟩
      rw [ite_eq_right (by simp [hT])]
      simp only [hc]
      exact run_lift_bind.2 (.inl ⟨_, hs, (run_pure _ _).2 rfl⟩)
    | denote hreg hargs hT hc hx hlen h =>
      rw [ite_eq_right (by simp [hreg])]
      refine (run_liftExcept_bind hne).2 ⟨_, hargs, ?_⟩
      rw [ite_eq_right (by simp [hT])]
      simp only [hc]
      exact run_lift_bind.2 (.inl ⟨_, hx, (run_liftExcept_bind hne).2 ⟨_, Env.bind_ok _ _ hlen, h⟩⟩)
    | callUB hreg hargs hT hc hg hen hx =>
      rw [ite_eq_right (by simp [hreg])]
      refine (run_liftExcept_bind hne).2 ⟨_, hargs, ?_⟩
      rw [ite_eq_right (by simp [hT])]
      cases hc with
      | fixed hc =>
        simp only [hc, hg]
        exact (Func.callWith_bind_run hne).2 ⟨_, hen, (run_bind _ _ _).2 (.inr (.inr ⟨_, hx, rfl⟩))⟩
      | picked hc hs =>
        simp only [hc]
        refine run_lift_bind.2 (.inl ⟨_, hs, ?_⟩)
        simp only [hg]
        exact (Func.callWith_bind_run hne).2 ⟨_, hen, (run_bind _ _ _).2 (.inr (.inr ⟨_, hx, rfl⟩))⟩
    | callExh hreg hargs hT hc hg hen hx =>
      rw [ite_eq_right (by simp [hreg])]
      refine (run_liftExcept_bind hne).2 ⟨_, hargs, ?_⟩
      rw [ite_eq_right (by simp [hT])]
      cases hc with
      | fixed hc =>
        simp only [hc, hg]
        exact (Func.callWith_bind_run hne).2 ⟨_, hen, (run_bind _ _ _).2 (.inl ⟨_, hx, rfl⟩)⟩
      | picked hc hs =>
        simp only [hc]
        refine run_lift_bind.2 (.inl ⟨_, hs, ?_⟩)
        simp only [hg]
        exact (Func.callWith_bind_run hne).2 ⟨_, hen, (run_bind _ _ _).2 (.inl ⟨_, hx, rfl⟩)⟩
    | callRet hreg hargs hT hc hg hen hx hty hlen h =>
      rw [ite_eq_right (by simp [hreg])]
      refine (run_liftExcept_bind hne).2 ⟨_, hargs, ?_⟩
      rw [ite_eq_right (by simp [hT])]
      cases hc with
      | fixed hc =>
        simp only [hc, hg]
        refine (Func.callWith_bind_run hne).2 ⟨_, hen, (run_bind _ _ _).2 (.inl ⟨_, hx, ?_⟩)⟩
        dsimp only
        rw [ite_eq_left hty]
        exact (run_liftExcept_bind hne).2 ⟨_, Env.bind_ok _ _ hlen, h⟩
      | picked hc hs =>
        simp only [hc]
        refine run_lift_bind.2 (.inl ⟨_, hs, ?_⟩)
        simp only [hg]
        refine (Func.callWith_bind_run hne).2 ⟨_, hen, (run_bind _ _ _).2 (.inl ⟨_, hx, ?_⟩)⟩
        dsimp only
        rw [ite_eq_left hty]
        exact (run_liftExcept_bind hne).2 ⟨_, Env.bind_ok _ _ hlen, h⟩
    | extUB hreg hargs hT hc hg hd =>
      rw [ite_eq_right (by simp [hreg])]
      refine (run_liftExcept_bind hne).2 ⟨_, hargs, ?_⟩
      rw [ite_eq_right (by simp [hT])]
      cases hc with
      | fixed hc =>
        simp only [hc, hg]
        simp only [hd, ↓reduceIte]
        exact run_lift_bind.2 (.inr ⟨_, rfl, rfl⟩)
      | picked hc hs =>
        simp only [hc]
        refine run_lift_bind.2 (.inl ⟨_, hs, ?_⟩)
        simp only [hg, hd, ↓reduceIte]
        exact run_lift_bind.2 (.inr ⟨_, rfl, rfl⟩)
    | pickUB hreg hargs hT hc hx =>
      rw [ite_eq_right (by simp [hreg])]
      refine (run_liftExcept_bind hne).2 ⟨_, hargs, ?_⟩
      rw [ite_eq_right (by simp [hT])]
      simp only [hc]
      exact run_lift_bind.2 (.inr ⟨_, hx, rfl⟩)

/-- A run with no fuel runs out of fuel, and only so. -/
theorem Func.run_runOps_zero {M : Module d} {f : Func d} {env : Env d} {os : List (Operation d)}
    {e : Ev (Except Stuck (Result (List (DVal d) × Nat)))} :
    (Func.runOps (m := SetM) M 0 f env os).run e ↔ e = .ok (.ok .fuelExhausted) := by
  simp only [Func.runOps]; exact run_pure _ _

/-- A block with no op left is stuck. -/
theorem Func.run_runOps_nil {M : Module d} {n : Nat} {f : Func d} {env : Env d}
    {e : Ev (Except Stuck (Result (List (DVal d) × Nat)))} (hne : Ev.NotStuck e) :
    ¬ (Func.runOps (m := SetM) M (n + 1) f env []).run e := by
  simp only [Func.runOps]
  exact fun h => hne _ ((run_liftExcept _ _).1 h)

end Koan
