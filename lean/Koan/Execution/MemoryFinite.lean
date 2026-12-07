import Koan.Execution.MemoryCalls
import Koan.Execution.MemoryObligationLaws
import Koan.Execution.Modes

/-!
# Ops of finitely many outcomes

Reading divergence as "every budget can be exhausted" assumes that every
choice has finitely many options (the section on observable behaviour). With
memory, an op's outcome is its results, or where control goes, with the
memories it ends with. An op has _finitely many outcomes_ when, from each
memories, the results it may end with and the memories they come with are
among those of a list. UB is not counted: a path that hits UB ends there.

A computation of the set monad that a tree of choices denotes has finitely
many outcomes: a choice of _w_ bits has 2 to the power _w_ options, and each
leaf ends one path. Lifted into the state layer, it keeps the memories and so
keeps finitely many outcomes.

When every op that runs by its own rule has finitely many outcomes, a run of
ops with memory at one budget returns finitely many things, calls and
recursion included (`Koan.Execution.MemoryFiniteRets`).
-/

namespace Koan

open SetM Memory

/-! # Finitely many outcomes -/

section

variable {σ α β γ : Type}

/-- A computation of the set monad has finitely many results: each result it
may end with is in a list. -/
def SetM.FinitelyMany (x : SetM α) : Prop :=
  ∃ L : List α, ∀ a, x (.ok a) → a ∈ L

/-- A computation of the state layer has finitely many outcomes: from each
memories, each result it may end with, with the memories it ends with, is in
a list. -/
def FinitelyMany (c : StateT σ SetM α) : Prop :=
  ∀ S, ∃ L : List (α × σ), ∀ x, c S (.ok x) → x ∈ L

/-- A computation of the set monad, lifted into the state layer, keeps
finitely many results: it keeps the memories. -/
theorem FinitelyMany.lift {x : SetM α} (h : x.FinitelyMany) :
    FinitelyMany (σ := σ) (StateT.lift x) := fun S => by
  obtain ⟨L, hL⟩ := h
  refine ⟨L.map (·, S), fun p hp => ?_⟩
  rcases (SetM.lift_apply x S _).1 hp with ⟨a, ha, he⟩ | ⟨_, _, he⟩
  · cases he
    exact List.mem_map.2 ⟨a, hL a ha, rfl⟩
  · cases he

/-- A computation that returns at once has one outcome. -/
theorem FinitelyMany.pure (a : α) : FinitelyMany (Pure.pure a : StateT σ SetM α) :=
  fun S => ⟨[(a, S)], fun _ h => by cases h; exact List.mem_singleton_self _⟩

/-- The set of a tree of choices has finitely many results: a choice of `w`
bits has `2 ^ w` options. -/
theorem ChoiceTree.toSet_finitelyMany {ε : Type} : ∀ t : ChoiceTree ε α, t.toSet.FinitelyMany
  | .pure a => ⟨[a], fun _ h => by cases h; exact List.mem_singleton_self _⟩
  | .ub _ => ⟨[], fun _ h => nomatch h⟩
  | .noOutcome _ => ⟨[], fun _ h => h.elim⟩
  | .choose w _ k => by
    have hk := fun b => ChoiceTree.toSet_finitelyMany (k b)
    refine ⟨(allBits w).flatMap fun b => Classical.choose (hk b), fun a ⟨b, hb⟩ => ?_⟩
    exact List.mem_flatMap.2 ⟨b, mem_allBits b, Classical.choose_spec (hk b) a hb⟩

/-- When each member of a list has a list that covers what it relates to,
one list covers what every member relates to. -/
theorem List.exists_cover {P : α → β → Prop} :
    ∀ {L : List α}, (∀ a ∈ L, ∃ C : List β, ∀ b, P a b → b ∈ C) →
      ∃ C : List β, ∀ a ∈ L, ∀ b, P a b → b ∈ C
  | [], _ => ⟨[], fun _ h => nomatch h⟩
  | a :: L, h => by
    obtain ⟨C₁, h₁⟩ := h a List.mem_cons_self
    obtain ⟨C₂, h₂⟩ := List.exists_cover fun a' ha' => h a' (List.mem_cons_of_mem _ ha')
    refine ⟨C₁ ++ C₂, fun a' ha' b hb => ?_⟩
    rcases List.mem_cons.1 ha' with rfl | ha'
    · exact List.mem_append_left _ (h₁ b hb)
    · exact List.mem_append_right _ (h₂ a' ha' b hb)

/-- When each member of a list has a budget from which on `Q` holds of it,
one budget serves every member. -/
theorem List.exists_budget {Q : α → Nat → Prop} (hQ : ∀ a {m m' : Nat}, m ≤ m' → Q a m → Q a m') :
    ∀ {L : List α}, (∀ a ∈ L, ∃ m, Q a m) → ∃ m, ∀ a ∈ L, Q a m
  | [], _ => ⟨0, fun _ h => nomatch h⟩
  | a :: L, h => by
    obtain ⟨m₁, h₁⟩ := h a List.mem_cons_self
    obtain ⟨m₂, h₂⟩ := List.exists_budget hQ fun a' ha' => h a' (List.mem_cons_of_mem _ ha')
    refine ⟨max m₁ m₂, fun a' ha' => ?_⟩
    rcases List.mem_cons.1 ha' with rfl | ha'
    · exact hQ _ (Nat.le_max_left _ _) h₁
    · exact hQ _ (Nat.le_max_right _ _) (h₂ a' ha')

/-- A run returns finitely many things: each thing it may return is in a
list. -/
def FinitelyManyRets (s : ExceptT Stuck SetM (Result β)) : Prop :=
  ∃ L : List β, ∀ b, s.run (.ok (.ok (.ret b))) → b ∈ L

/-- A run with its returns mapped returns finitely many things when the run
does. -/
theorem FinitelyManyRets.mapVal {s : ExceptT Stuck SetM (Result (α × Nat))} (F : α → γ)
    (h : FinitelyManyRets s) : FinitelyManyRets (Result.mapVal F <$> s) := by
  obtain ⟨L, hL⟩ := h
  refine ⟨L.map fun p => (F p.1, p.2), fun b hb => ?_⟩
  rcases (SetM.run_map _ _ _).1 hb with ⟨r, hr, he⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩
  · match r, hr, he with
    | .ret (a, k), hr, he =>
      cases he
      exact List.mem_map.2 ⟨(a, k), hL _ hr, rfl⟩
    | .fuelExhausted, _, he => cases he
  · cases he
  · cases he

end

/-! # Ops of finitely many outcomes -/

variable {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem]
  {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d (StateT (Memories Mem unit) SetM)]

variable (σ : Type) in
/-- What a call does at the places of a signature (#53) has finitely many
outcomes in the state layer: the slot of a result, the argument a callee
receives and the result a call gives. -/
def HooksFinite (d : Dialect) [TyDenote d.Ty] [DialectSignature d]
    [DialectDenote d (StateT σ SetM)] : Prop :=
  (∀ (as : List Attr) (t : d.Ty),
      FinitelyMany (DialectDenote.resultSlot (d := d) (m := StateT σ SetM) as t)) ∧
    (∀ (as : List Attr) (t : d.Ty) (x : toType t),
      FinitelyMany (DialectDenote.enterArg (d := d) (m := StateT σ SetM) as t x)) ∧
    ∀ (as : List Attr) (t : d.Ty) (s : Option (toType t)) (x : toType t),
      FinitelyMany (DialectDenote.leaveResult (d := d) (m := StateT σ SetM) as t s x)

/-- Calls that do the default at the places of a signature have finitely
many outcomes there. -/
theorem HooksFinite.of_default {σ : Type} {d : Dialect} [TyDenote d.Ty] [DialectSignature d]
    [DialectDenote d (StateT σ SetM)] (h : HooksDefault d (StateT σ SetM)) : HooksFinite σ d :=
  ⟨fun as t => by rw [h.resultSlot]; exact FinitelyMany.pure _,
    fun as t x => by rw [h.enterArg]; exact FinitelyMany.pure _,
    fun as t s x => by rw [h.leaveResult]; exact FinitelyMany.pure _⟩

/-- Every op of `d` that runs by its own rule, a terminator or an op with no
callee, has finitely many outcomes with memory, from each operands, as an op
that is not a terminator and as a terminator; and so has the rule of every
op whose callee is picked, whatever the run says it can call, and what a
call does at the places of a signature. -/
def OpsFinite (d : Dialect) [TyDenote d.Ty] [DialectSignature d] [DialectCall d] (Mem : Type)
    (unit : Mem → Nat) [DialectDenote d (StateT (Memories Mem unit) SetM)] : Prop :=
  (∀ op : d.Op, isTerminator op = true ∨ callee? op = none → ∀ args : HVector toType (sig op),
    (isTerminator op = false →
      FinitelyMany (DialectDenote.denote (m := StateT (Memories Mem unit) SetM) op args)) ∧
    (isTerminator op = true →
      FinitelyMany (DialectDenote.exit (m := StateT (Memories Mem unit) SetM) op args))) ∧
  (∀ op : d.Op, callee? op = some .picked → ∀ (ok : Name → Bool) (args : HVector toType (sig op)),
    FinitelyMany (DialectDenote.pick (m := StateT (Memories Mem unit) SetM) op ok args)) ∧
  HooksFinite (Memories Mem unit) d

omit [DecidableEq Mem] in
/-- An op, on its operands, from given memories, calls finitely many
symbols on finitely many arguments from finitely many memories, when the
rule of each op whose callee is picked has finitely many outcomes. -/
theorem Func.MemCallsAt.cover (hfin : OpsFinite d Mem unit) (M : Module d) (o : Operation d)
    (args : HVector toType (sig o.op)) (S : Memories Mem unit) :
    ∃ T : List (Name × List (DVal d) × Nat × Memories Mem unit),
      ∀ n s ts (cargs : HVector toType ts) n' S₁,
        Func.MemCallsAt M o args S n s ts cargs n' S₁ → (s, cargs.toDVals, n - n', S₁) ∈ T := by
  cases hc : callee? o.op with
  | none => exact ⟨[], fun _ _ _ _ _ _ h => by cases h <;> simp_all⟩
  | some c =>
  cases c with
  | fixed s =>
    refine ⟨[(s, args.toDVals, 0, S)], fun n s' ts cargs n' S₁ h => ?_⟩
    cases h with
    | fixed hc' =>
      rw [hc'] at hc; cases hc; rw [Nat.sub_self]; exact List.mem_singleton_self _
    | picked hc' => rw [hc'] at hc; cases hc
  | picked =>
    obtain ⟨L, hL⟩ := hfin.2.1 o.op hc (M.callable (sig o.op).tail (returnTypes o.op)) args S
    refine ⟨L.map fun p => (p.1, args.tail.toDVals, 1, p.2), fun n s' ts cargs n' S₁ h => ?_⟩
    cases h with
    | fixed hc' => rw [hc'] at hc; cases hc
    | picked _ hs => rw [show _ + 1 - _ = 1 by omega]; exact List.mem_map.2 ⟨_, hL _ hs, rfl⟩

omit [DecidableEq Mem] in
/-- A tail call, on its operands, from given memories, calls finitely many
symbols on finitely many arguments from finitely many memories, when the
rule of each op whose callee is picked has finitely many outcomes. -/
theorem Func.MemTailsAt.cover (hfin : OpsFinite d Mem unit) (M : Module d) (f : Func d)
    (o : Operation d)
    (args : HVector toType (sig o.op)) (S : Memories Mem unit) :
    ∃ T : List (Name × List (DVal d) × Nat × Memories Mem unit),
      ∀ n s ts (cargs : HVector toType ts) n' S₁,
        Func.MemTailsAt M f o args S n s ts cargs n' S₁ → (s, cargs.toDVals, n - n', S₁) ∈ T := by
  cases hc : callee? o.op with
  | none => exact ⟨[], fun _ _ _ _ _ _ h => by cases h <;> simp_all⟩
  | some c =>
  cases c with
  | fixed s =>
    refine ⟨[(s, args.toDVals, 0, S)], fun n s' ts cargs n' S₁ h => ?_⟩
    cases h with
    | fixed hc' =>
      rw [hc'] at hc; cases hc; rw [Nat.sub_self]; exact List.mem_singleton_self _
    | picked hc' => rw [hc'] at hc; cases hc
  | picked =>
    obtain ⟨L, hL⟩ := hfin.2.1 o.op hc (M.tailCallable (sig o.op).tail f.results) args S
    refine ⟨L.map fun p => (p.1, args.tail.toDVals, 1, p.2), fun n s' ts cargs n' S₁ h => ?_⟩
    cases h with
    | fixed hc' => rw [hc'] at hc; cases hc
    | picked _ hs => rw [show _ + 1 - _ = 1 by omega]; exact List.mem_map.2 ⟨_, hL _ hs, rfl⟩

/-! # Runs at a budget -/

section

variable {M : Module d} {g : Func d} {args : List (DVal d)} {body : List (Operation d)}
  {S : Memories Mem unit}

/-- A run of ops with memory that does not run out of fuel at a budget does
not at any larger one. -/
theorem Func.memOps_notExhausted_up {f : Func d} {env : Env d} {os : List (Operation d)}
    {m m' : Nat} (hle : m ≤ m')
    (h : ¬ (Func.memOps M m f env os S).run (.ok (.ok .fuelExhausted))) :
    ¬ (Func.memOps M m' f env os S).run (.ok (.ok .fuelExhausted)) := fun h' => h (by
  have := Func.memOps_exhausted_down M m (m' - m) f env os S
  rw [Nat.add_sub_cancel' hle] at this
  exact this h')

/-- A run in a call's frame that does not run out of fuel at a budget does
not at any larger one. -/
theorem Func.memCall_notExhausted_up {m m' : Nat} (hle : m ≤ m')
    (h : ¬ (Func.memCall M m g args body S).run (.ok (.ok .fuelExhausted))) :
    ¬ (Func.memCall M m' g args body S).run (.ok (.ok .fuelExhausted)) := fun h' => h (by
  have := Func.memCall_exhausted_down (n := m) (j := m' - m) (M := M) (g := g) (args := args)
    (body := body) (S := S)
  rw [Nat.add_sub_cancel' hle] at this
  exact this h')

end

/-- A path of a call of the op `o` of `f`, with `n` steps for the call, to
the symbol `s` on the arguments `dvs`, from the memories `S₁`, that runs
out of fuel: in the callee, or in the rest of `f`'s ops after the callee
returns. -/
def Func.CallRunsOut (M : Module d) (n : Nat) (f : Func d) (env : Env d) (o : Operation d)
    (os : List (Operation d)) (s : Name) (dvs : List (DVal d)) (S₁ : Memories Mem unit) : Prop :=
  ∃ g p, M.func? s = some g ∧ g.enter dvs = .ok p ∧
    ((Func.memCall M n g dvs p.1 S₁).run (.ok (.ok .fuelExhausted)) ∨
      ∃ vs T k, (Func.memCall M n g dvs p.1 S₁).run (.ok (.ok (.ret ((vs, T), k)))) ∧
        vs.map (·.1) = returnTypes o.op ∧ (o.results.map (·.1)).length = vs.length ∧
        (Func.memOps M (min k n) f ((o.results.map (·.1)).zip vs ++ env) os T).run
          (.ok (.ok .fuelExhausted)))

/-- A call that runs out of fuel with `j` more steps runs out of fuel with
fewer. -/
theorem Func.CallRunsOut.down {M : Module d} {n j : Nat} {f : Func d} {env : Env d}
    {o : Operation d} {os : List (Operation d)} {s : Name} {dvs : List (DVal d)}
    {S₁ : Memories Mem unit} (h : Func.CallRunsOut M (n + j) f env o os s dvs S₁) :
    Func.CallRunsOut M n f env o os s dvs S₁ := by
  obtain ⟨g, p, hg, hen, hx | ⟨vs, T, k, hx, hty, hlen, h⟩⟩ := h
  · refine ⟨g, p, hg, hen, .inl ?_⟩
    exact Func.memCall_exhausted_down hx
  · have hle := Func.memCall_left_le M (n + j) _ _ _ _ _ _ hx
    rcases (Func.memCall_ahead M n j _ _ _ _).down_ret _ k hx with ⟨hj, hx'⟩ | hx'
    · refine ⟨g, p, hg, hen, .inr ⟨vs, T, k - j, hx', hty, hlen, ?_⟩⟩
      have hle' : k - j ≤ n := by omega
      have hmin : min k (n + j) = (k - j) + j := by omega
      rw [hmin] at h
      rw [Nat.min_eq_left hle']
      exact Func.memOps_exhausted_down M (k - j) j _ _ _ _ h
    · exact ⟨g, p, hg, hen, .inl hx'⟩

end Koan
