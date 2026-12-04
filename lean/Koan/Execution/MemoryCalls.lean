import Koan.Execution.MemoryFrameRuns
import Koan.Execution.BlackBox
import Koan.Memory.Refine

/-!
# Runs of a function from given memories

A run with memory starts from the memories that hold its starting
allocations, and an observer sees what
it returns (the section on runs with memory). A call is a run of its callee
too, but from the memories that its caller reached, and its caller goes on
from the memories that the callee leaves. So refinement through calls with
memory compares the runs of a function _from given memories_, and what they
return with the memories they end with: an observation of a run from given
memories is the values it returns and the memories it ends with, and one
refines another when the values refine the other's and the memories refine
the other's.

Such a run is its entry block's ops run in a frame, as every call's callee
is, with what they return finished:

* it returns what its entry block's ops return, with the memories they end
  with, the frame left; it runs out of fuel when they do; it hits UB when
  they do;
* it is fuel-monotone, as the runs with memory are;
* the runs with memory of a function are its runs from the memories a run
  starts with, with the memories they end with dropped. So when its runs
  from those memories refine others', so do its runs with memory.

A run in a call's frame with more fuel is ahead of the run with less, from
the same memories (`Koan.Execution.MemoryFrameRuns`).
-/

namespace Koan

open SetM Memory

variable {α β : Type}

/-- A way a function's run ends, read from given memories with the memories
it ends with: a return carries them, and a run out of fuel shows none. -/
def Result.withMem {σ : Type} : Result α × σ → Result (α × σ)
  | (.ret a, S) => .ret (a, S)
  | (.fuelExhausted, _) => .fuelExhausted

/-- A path of a run of ops, finished, is a path of the run of ops without
the steps it leaves. -/
theorem Result.finish_id_run {X : ExceptT Stuck SetM (Result (α × Nat))}
    {e : Ev (Except Stuck (Result α))} :
    (Result.finish id X).run e ↔ ∃ e', X.run e' ∧ e = e'.dropLeft := by
  unfold Result.finish
  rw [run_bind]
  constructor
  · rintro (⟨r, hr, h⟩ | ⟨st, hst, rfl⟩ | ⟨u, hu, rfl⟩)
    · match r, hr, h with
      | .ret (a, k), hr, h => exact ⟨_, hr, (run_pure _ _).1 h⟩
      | .fuelExhausted, hr, h => exact ⟨_, hr, (run_pure _ _).1 h⟩
    · exact ⟨_, hst, rfl⟩
    · exact ⟨_, hu, rfl⟩
  · rintro ⟨e', he', rfl⟩
    match e', he' with
    | .ok (.ok (.ret (a, k))), he' => exact .inl ⟨_, he', rfl⟩
    | .ok (.ok .fuelExhausted), he' => exact .inl ⟨_, he', rfl⟩
    | .ok (.error st), he' => exact .inr (.inl ⟨st, he', rfl⟩)
    | .ub r, he' => exact .inr (.inr ⟨r, he', rfl⟩)

section

variable {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem]
  {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d (StateT (Memories Mem unit) SetM)]

/-! # Runs of a function from given memories -/

/-- The runs of the function `f` of the module `M` from given memories: on
each argument vector and from each memories, its run with memory at each
budget, which returns its values with the memories it ends with. -/
def Func.memRunsFrom (M : Module d) (f : Func d) :
    FuncRuns (HVector toType (f.params.map (·.2)) × Memories Mem unit)
      (List (DVal d) × Memories Mem unit) :=
  fun p n => (Result.withMem <$> fromState (f.run M (m := StateT (Memories Mem unit) SetM) p.1 n) p.2 :
    ExceptT Stuck SetM (Result (List (DVal d) × Memories Mem unit)))

/-- A run of a function from given memories that starts is its entry
block's ops run in a frame, finished. -/
theorem Func.memRunsFrom_enter (M : Module d) (f : Func d)
    (a : HVector toType (f.params.map (·.2))) (S : Memories Mem unit) (n : Nat)
    {body : List (Operation d)} {env : Env d} (hen : f.enter a.toDVals = .ok (body, env)) :
    f.memRunsFrom M (a, S) n = Result.finish id (Func.memCall M n f env body S) := by
  simp only [Func.memRunsFrom, Func.run_of_enter M f a n hen, fromState_bind, map_bind, Result.finish, Func.memCall, runFrom,
    bind_map_left]
  refine congrArg (fromState _ S >>= ·) (funext fun q => ?_)
  obtain ⟨r, S'⟩ := q
  cases r with
  | ret p => simp only [fromState_pure, map_pure]; rfl
  | fuelExhausted => simp only [fromState_pure, map_pure]; rfl

/-- A path of a function's run from given memories that is not stuck is a
path of its entry block's ops in a frame, from those memories, without the
steps it leaves; and each such path is one of the function's run. -/
theorem Func.memRunsFrom_run {M : Module d} {f : Func d} {a : HVector toType (f.params.map (·.2))}
    {S : Memories Mem unit} {n : Nat} {x : Ev (Except Stuck (Result (List (DVal d) × Memories Mem unit)))}
    (hne : Ev.NotStuck x) :
    (f.memRunsFrom M (a, S) n) x ↔
      ∃ p, f.enter a.toDVals = .ok p ∧ ∃ e, (Func.memCall M n f p.2 p.1 S).run e ∧ x = e.dropLeft := by
  cases hen : f.enter a.toDVals with
  | error st =>
    refine ⟨fun h => ?_, fun ⟨_, h, _⟩ => nomatch h⟩
    have hx := fun {e'} => Func.fromState_run_stuck M f a n S hen (e := e')
    rcases (SetM.run_map _ _ _).1 h with ⟨_, h1, -⟩ | ⟨_, h1, rfl⟩ | ⟨_, h1, -⟩
    · cases hx h1
    · exact absurd rfl (hne _)
    · cases hx h1
  | ok p =>
    obtain ⟨body, env⟩ := p
    rw [Func.memRunsFrom_enter M f a S n hen]
    refine Result.finish_id_run.trans ?_
    exact ⟨fun ⟨e, he, hx⟩ => ⟨_, rfl, e, he, hx⟩, fun ⟨_, h, e, he, hx⟩ => by cases h; exact ⟨e, he, hx⟩⟩

/-- The runs of every function from given memories are fuel-monotone. -/
theorem Func.memRunsFrom_fuelMonotone (M : Module d) (f : Func d)
    (a : HVector toType (f.params.map (·.2))) (S : Memories Mem unit) :
    FuelMonotone (f.memRunsFrom M (a, S)) := by
  have up : ∀ n j e, e ≠ .ok (.ok .fuelExhausted) → (∀ st, e ≠ .ok (.error st)) →
      f.memRunsFrom M (a, S) n e → f.memRunsFrom M (a, S) (n + j) e := by
    intro n j e hne hst hs
    obtain ⟨⟨body, env⟩, hen, -⟩ := (Func.memRunsFrom_run hst).1 hs
    rw [Func.memRunsFrom_enter M f a S _ hen] at hs ⊢
    exact (Func.memCall_ahead M n j f env body S).finish_up id hne hst hs
  have down : ∀ n j e, e ≠ .ok (.ok .fuelExhausted) → (∀ st, e ≠ .ok (.error st)) →
      f.memRunsFrom M (a, S) (n + j) e →
      f.memRunsFrom M (a, S) n e ∨ f.memRunsFrom M (a, S) n (.ok (.ok .fuelExhausted)) := by
    intro n j e hne hst ht
    obtain ⟨⟨body, env⟩, hen, -⟩ := (Func.memRunsFrom_run hst).1 ht
    rw [Func.memRunsFrom_enter M f a S _ hen] at ht ⊢
    exact (Func.memCall_ahead M n j f env body S).finish_down id hne hst ht
  constructor
  · intro n m o hnm ho hs
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hnm
    cases o with
    | ret _ | ub _ => exact up n j _ (fun h => nomatch h) (fun _ h => nomatch h) hs
    | fuelExhausted => exact absurd rfl ho
  · intro n m o hnm ho ht
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hnm
    cases o with
    | ret _ | ub _ => exact down n j _ (fun h => nomatch h) (fun _ h => nomatch h) ht
    | fuelExhausted => exact absurd rfl ho

/-- A function's run from given memories that runs out of fuel runs out of
fuel with fewer steps. -/
theorem Func.memRunsFrom_exhausted_down {M : Module d} {f : Func d}
    {a : HVector toType (f.params.map (·.2))} {S : Memories Mem unit} {n m : Nat} (h : n ≤ m)
    (hm : (f.memRunsFrom M (a, S) m).outcomes .fuelExhausted) :
    (f.memRunsFrom M (a, S) n).outcomes .fuelExhausted := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨p, hp, e, he, hx⟩ :=
    (Func.memRunsFrom_run (x := .ok (.ok .fuelExhausted)) (fun _ h => nomatch h)).1 hm
  match e, he, hx with
  | .ok (.ok (.ret _)), _, hx | .ub _, _, hx | .ok (.error _), _, hx => cases hx
  | .ok (.ok .fuelExhausted), he, _ =>
    refine (Func.memRunsFrom_run (x := .ok (.ok .fuelExhausted)) (fun _ h => nomatch h)).2
      ⟨p, hp, .ok (.ok .fuelExhausted), ?_, rfl⟩
    rw [Func.memCall_eq] at he ⊢
    rcases (SetM.run_map _ _ _).1 he with ⟨r, hr, he⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩
    · match r, hr, he with
      | .fuelExhausted, hr, _ =>
        exact (SetM.run_map _ _ _).2 (.inl ⟨_, Func.memOps_exhausted_down M n j _ _ _ _ hr, rfl⟩)
      | .ret _, _, he => cases he
    · cases he
    · cases he

end

/-! # Runs with memory, from the memories a run starts with -/

section

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectEffects d] [DialectMemDenote d] [TyRefinement d.Ty] {N : Type} [DecidableEq N]
  (lay : N → MemLayout) (ρ : DialectEffects.Mem d → N) (L : RunItems)

omit [TyRefinement d.Ty] in
/-- A run with memory is the run from the memories a run starts with, with
the memories
it ends with dropped. -/
theorem Func.memRuns_eq_fromState (M : Module d) (f : Func d)
    (a : HVector toType (f.params.map (·.2))) (n : Nat) :
    letI := DialectMemDenote.denoteAt (d := d) lay ρ L
    f.memRuns lay ρ L M a n = (Prod.fst <$> fromState
      (f.run M (m := StateT (Memories N (unitsOf lay)) SetM) a n) (RunItems.start d lay ρ L)).run :=
  fromState_fst _ _

variable {M : Module d} {f : Func d} {a : HVector toType (f.params.map (·.2))} {n : Nat}

omit [TyRefinement d.Ty] in
/-- A run with memory returns what the run from the memories a run starts
with returns,
with whatever memories that run ends with. -/
theorem Func.memRuns_ret_iff {vs : List (DVal d)} :
    letI := DialectMemDenote.denoteAt (d := d) lay ρ L
    (f.memRuns lay ρ L M a n).outcomes (.ret vs) ↔
      ∃ T, (f.memRunsFrom M (a, (RunItems.start d lay ρ L)) n).outcomes
        (.ret (vs, T)) := by
  letI := DialectMemDenote.denoteAt (d := d) lay ρ L
  simp only [Run.outcomes, Func.memRunsFrom, Func.memRuns_eq_fromState]
  constructor
  · intro h
    rcases (SetM.run_map _ _ _).1 h with ⟨⟨r, T⟩, hr, he⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩
    · cases he
      exact ⟨T, (SetM.run_map _ _ _).2 (.inl ⟨_, hr, rfl⟩)⟩
    · cases he
    · cases he
  · rintro ⟨T, h⟩
    rcases (SetM.run_map _ _ _).1 h with ⟨⟨r, T'⟩, hr, he⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩
    · cases r with
      | ret _ => cases he; exact (SetM.run_map _ _ _).2 (.inl ⟨_, hr, rfl⟩)
      | fuelExhausted => cases he
    · cases he
    · cases he

omit [TyRefinement d.Ty] in
/-- A run with memory hits UB exactly when the run from the memories a run
starts with
does. -/
theorem Func.memRuns_ub_iff {r : String} :
    letI := DialectMemDenote.denoteAt (d := d) lay ρ L
    (f.memRuns lay ρ L M a n).outcomes (.ub r) ↔
      (f.memRunsFrom M (a, (RunItems.start d lay ρ L)) n).outcomes (.ub r) := by
  letI := DialectMemDenote.denoteAt (d := d) lay ρ L
  simp only [Run.outcomes, Func.memRunsFrom, Func.memRuns_eq_fromState]
  constructor
  · intro h
    rcases (SetM.run_map _ _ _).1 h with ⟨_, _, he⟩ | ⟨_, _, he⟩ | ⟨_, hr, he⟩
    · cases he
    · cases he
    · cases he
      exact (SetM.run_map _ _ _).2 (.inr (.inr ⟨_, hr, rfl⟩))
  · intro h
    rcases (SetM.run_map _ _ _).1 h with ⟨_, _, he⟩ | ⟨_, _, he⟩ | ⟨_, hr, he⟩
    · cases he
    · cases he
    · cases he
      exact (SetM.run_map _ _ _).2 (.inr (.inr ⟨_, hr, rfl⟩))

omit [TyRefinement d.Ty] in
/-- A run with memory runs out of fuel exactly when the run from the empty
memories does. -/
theorem Func.memRuns_exhausted_iff :
    letI := DialectMemDenote.denoteAt (d := d) lay ρ L
    (f.memRuns lay ρ L M a n).outcomes .fuelExhausted ↔
      (f.memRunsFrom M (a, (RunItems.start d lay ρ L))
        n).outcomes .fuelExhausted := by
  letI := DialectMemDenote.denoteAt (d := d) lay ρ L
  simp only [Run.outcomes, Func.memRunsFrom, Func.memRuns_eq_fromState]
  constructor
  · intro h
    rcases (SetM.run_map _ _ _).1 h with ⟨⟨r, T⟩, hr, he⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩
    · cases r with
      | ret _ => cases he
      | fuelExhausted => exact (SetM.run_map _ _ _).2 (.inl ⟨_, hr, rfl⟩)
    · cases he
    · cases he
  · intro h
    rcases (SetM.run_map _ _ _).1 h with ⟨⟨r, T⟩, hr, he⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩
    · cases r with
      | ret _ => cases he
      | fuelExhausted => exact (SetM.run_map _ _ _).2 (.inl ⟨_, hr, rfl⟩)
    · cases he
    · cases he

/-- The runs with memory of a function refine those of another when their
runs from the memories a run starts with do: they are those runs, with the memories they
end with dropped. -/
theorem Func.memRuns_isRefinedBy_of_from {M M' : Module d} {f f' : Func d}
    {a : HVector toType (f.params.map (·.2))} {a' : HVector toType (f'.params.map (·.2))}
    (h : letI := DialectMemDenote.denoteAt (d := d) lay ρ L
      observable (f.memRunsFrom M (a, (RunItems.start d lay ρ L))) ⊑
        observable (f'.memRunsFrom M' (a', (RunItems.start d lay ρ L)))) :
    observable (f.memRuns lay ρ L M a) ⊑ observable (f'.memRuns lay ρ L M' a') := by
  letI := DialectMemDenote.denoteAt (d := d) lay ρ L
  intro t ht
  match t, ht with
  | .ret vs', ⟨n, hn⟩ =>
    obtain ⟨T', h₀⟩ := (Func.memRuns_ret_iff lay ρ L).1 hn
    obtain ⟨s, hs, hle⟩ := h (.ret (vs', T')) ⟨n, h₀⟩
    match s, hs, hle with
    | .ub r, ⟨N, hN⟩, _ => exact ⟨.ub r, ⟨N, (Func.memRuns_ub_iff lay ρ L).2 hN⟩, trivial⟩
    | .ret (vs, T), ⟨N, hN⟩, hle =>
      exact ⟨.ret vs, ⟨N, (Func.memRuns_ret_iff lay ρ L).2 ⟨T, hN⟩⟩, hle.1⟩
    | .fuelExhausted, _, hle => exact hle.elim
  | .ub r', ⟨n, hn⟩ =>
    obtain ⟨s, hs, hle⟩ := h (.ub r') ⟨n, (Func.memRuns_ub_iff lay ρ L).1 hn⟩
    match s, hs, hle with
    | .ub r, ⟨N, hN⟩, _ => exact ⟨.ub r, ⟨N, (Func.memRuns_ub_iff lay ρ L).2 hN⟩, trivial⟩
    | .ret _, _, hle | .fuelExhausted, _, hle => exact hle.elim
  | .fuelExhausted, ht =>
    obtain ⟨s, hs, hle⟩ := h .fuelExhausted fun n => (Func.memRuns_exhausted_iff lay ρ L).1 (ht n)
    match s, hs, hle with
    | .ub r, ⟨N, hN⟩, _ => exact ⟨.ub r, ⟨N, (Func.memRuns_ub_iff lay ρ L).2 hN⟩, trivial⟩
    | .fuelExhausted, hs, _ =>
      exact ⟨.fuelExhausted, fun N => (Func.memRuns_exhausted_iff lay ρ L).2 (hs N), trivial⟩
    | .ret _, _, hle => exact hle.elim

end

end Koan
