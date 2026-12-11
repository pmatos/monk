import Koan.Execution.MemoryMonotone
import Koan.Execution.MemoryTotal

/-!
# The steps of a call, with memory

Progress with calls rests on the facts of the section on the steps of a
call. Those that speak of scope, of entering a function and of the symbol
table do not look at how a run computes, so they hold of runs with memory
as they are. The others are read here from given memories (the section on
how a run with memory ends):

* _A sequence has no stuck path, and has a path, when its parts do._ The
  second part runs from the memories that the first ended with, so it must
  have them from each of those memories.
* _A function returns values of its result types_, with memory too: the
  interpreter checks the types of the values that a function returns
  before it returns them, whatever its ops do to the memories, and a call's
  frame changes only the memories.
* _A function runs within its module, with memory_: as in the section on
  progress with calls, but each terminator keeps to its rules from any
  memories. A terminator whose exit goes to a successor names one that it
  has and gives no results, and one whose exit returns returns values of
  the function's result types. An op whose callee is picked (#48) picks
  only symbols that the module can call, from any memories, and a
  terminator that calls, a proper tail call, only symbols that the module
  can tail-call. A function
  that runs within its module,
  the exit of each of whose terminators is tied, runs within it with
  memory, at every naming: those exits go where they go in the set monad,
  and keep the memories, whatever its other ops do to them. In a dialect that lifts the
  set monad, every op is tied.
-/

namespace Koan

open SetM Memory

variable {σ ε α β : Type}

/-! # Paths from given memories -/

/-- A check of the interpreter that passes gives way to what follows it. -/
theorem liftExcept_ok_bind {m : Type → Type} [Monad m] [LawfulMonad m] (a : α)
    (g : α → ExceptT ε m β) : (liftExcept (Except.ok a : Except ε α) : ExceptT ε m α) >>= g = g a :=
  pure_bind a g

/-- A computation mapped has no stuck path when it has none. -/
theorem NoStuck.map {s : ExceptT Stuck SetM α} (f : α → β) (h : NoStuck s) : NoStuck (f <$> s) :=
  fun st hs => by
    rcases (SetM.run_map f s _).1 hs with ⟨_, _, he⟩ | ⟨er, her, he⟩ | ⟨_, _, he⟩
    · cases he
    · cases he
      exact h _ her
    · cases he

/-- A computation mapped has a path when it has one. -/
theorem HasPath.map {s : ExceptT Stuck SetM α} (f : α → β) (h : HasPath s) : HasPath (f <$> s) := by
  obtain ⟨e, he⟩ := h
  match e, he with
  | .ok (.ok a), he => exact ⟨_, (SetM.run_map f s _).2 (.inl ⟨a, he, rfl⟩)⟩
  | .ok (.error er), he => exact ⟨_, (SetM.run_map f s _).2 (.inr (.inl ⟨er, he, rfl⟩))⟩
  | .ub r, he => exact ⟨_, (SetM.run_map f s _).2 (.inr (.inr ⟨r, he, rfl⟩))⟩

variable {x : ExceptT Stuck (StateT σ SetM) α} {g : α → ExceptT Stuck (StateT σ SetM) β} {S : σ}

/-- `x >>= g`, from `S`, has no stuck path when `x` has none from `S`, and
`g` has none on each result of `x` from the memories it ended with. -/
theorem NoStuck.fromState_bind (hx : NoStuck (fromState x S))
    (hg : ∀ a S', (fromState x S).run (.ok (.ok (a, S'))) → NoStuck (fromState (g a) S')) :
    NoStuck (fromState (x >>= g) S) := by
  rw [Koan.fromState_bind]
  exact NoStuck.bind hx fun p hp => hg p.1 p.2 hp

/-- `x >>= g`, from `S`, has a path when `x` has one from `S`, and `g` has
one on each result of `x` from the memories it ended with. -/
theorem HasPath.fromState_bind (hx : HasPath (fromState x S))
    (hg : ∀ a S', (fromState x S).run (.ok (.ok (a, S'))) → HasPath (fromState (g a) S')) :
    HasPath (fromState (x >>= g) S) := by
  rw [Koan.fromState_bind]
  exact HasPath.bind hx fun p hp => hg p.1 p.2 hp

/-- A computation of the layer, lifted, is never stuck. -/
theorem NoStuck.fromState_lift (c : StateT σ SetM α) (S : σ) :
    NoStuck (fromState (ExceptT.lift c : ExceptT Stuck (StateT σ SetM) α) S) := by
  rw [Koan.fromState_lift]
  exact NoStuck.lift

/-- A computation of the layer, lifted, has a path from `S` when it has an
outcome from `S`. -/
theorem HasPath.fromState_lift {c : StateT σ SetM α} (h : ∃ e, c S e) :
    HasPath (fromState (ExceptT.lift c : ExceptT Stuck (StateT σ SetM) α) S) := by
  rw [Koan.fromState_lift]
  obtain ⟨e, he⟩ := h
  cases e with
  | ok p => exact ⟨_, (run_lift _ _).2 (.inl ⟨p, he, rfl⟩)⟩
  | ub r => exact ⟨_, (run_lift _ _).2 (.inr ⟨r, he, rfl⟩)⟩

/-- A way that a computation of the layer, lifted, ends with a result from
`S` is a way that it ends from `S`. -/
theorem fromState_lift_ok {c : StateT σ SetM α} {a : α} {S' : σ}
    (h : (fromState (ExceptT.lift c : ExceptT Stuck (StateT σ SetM) α) S).run (.ok (.ok (a, S')))) :
    c S (.ok (a, S')) := by
  rw [fromState_lift] at h
  rcases (run_lift _ _).1 h with ⟨_, h, he⟩ | ⟨_, _, he⟩
  · cases he
    exact h
  · cases he

/-! # A function returns values of its result types -/

section

variable {d : Dialect} [TyDenote d.Ty]

/-- Every return of `x`, from any memories, returns values of the types
`ts`. -/
def MemReturnsTypes (ts : List d.Ty)
    (x : ExceptT Stuck (StateT σ SetM) (Result (List (DVal d) × Nat))) : Prop :=
  ∀ S vs k S', (fromState x S).run (.ok (.ok (.ret (vs, k), S'))) → vs.map (·.1) = ts

namespace MemReturnsTypes

variable {ts : List d.Ty}

/-- `x >>= g` returns values of the types `ts` when `g` does on each
result. -/
theorem bind {β : Type} {x : ExceptT Stuck (StateT σ SetM) β}
    {g : β → ExceptT Stuck (StateT σ SetM) (Result (List (DVal d) × Nat))}
    (h : ∀ b, MemReturnsTypes ts (g b)) : MemReturnsTypes ts (x >>= g) := by
  intro S vs k S' hk
  rw [fromState_bind] at hk
  rcases (run_bind _ _ _).1 hk with ⟨p, _, hg⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩
  · exact h p.1 p.2 vs k S' hg
  · cases he
  · cases he

/-- A stuck computation returns nothing. -/
theorem of_stuck {r : String} :
    MemReturnsTypes ts (liftExcept (stuck r) :
      ExceptT Stuck (StateT σ SetM) (Result (List (DVal d) × Nat))) := by
  intro S _ _ _ hk
  rw [fromState_liftExcept] at hk
  exact nomatch (run_liftExcept _ _).1 hk

/-- A run that runs out of fuel returns nothing. -/
theorem exhausted :
    MemReturnsTypes ts (pure .fuelExhausted :
      ExceptT Stuck (StateT σ SetM) (Result (List (DVal d) × Nat))) := by
  intro S _ _ _ hk
  rw [fromState_pure] at hk
  exact nomatch (run_pure _ _).1 hk

/-- A return of values of the types `ts`. -/
theorem ret {vs : List (DVal d)} {k : Nat} (h : vs.map (·.1) = ts) :
    MemReturnsTypes ts (pure (.ret (vs, k)) :
      ExceptT Stuck (StateT σ SetM) (Result (List (DVal d) × Nat))) := by
  intro S _ _ _ hk
  rw [fromState_pure] at hk
  cases (run_pure _ _).1 hk
  exact h

/-- A run in a call's frame returns what the run returns. -/
theorem inFrame {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem]
    {x : ExceptT Stuck (StateT (Memories Mem unit) SetM) (Result (List (DVal d) × Nat))}
    (h : MemReturnsTypes ts x) : MemReturnsTypes ts (Koan.inFrame x) := by
  intro S vs k S' hk
  rw [fromState_inFrame] at hk
  rcases (SetM.run_map _ _ _).1 hk with ⟨p, hp, he⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩
  · obtain ⟨r, S''⟩ := p
    cases he
    exact h _ vs k S'' hp
  · cases he
  · cases he

/-- A tail call's callee returns what its run returns. -/
theorem inTail {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem]
    {x : ExceptT Stuck (StateT (Memories Mem unit) SetM) (Result (List (DVal d) × Nat))}
    (h : MemReturnsTypes ts x) : MemReturnsTypes ts (Koan.inTail x) := by
  intro S vs k S' hk
  rw [fromState_inTail] at hk
  exact h _ vs k S' hk

/-- A computation that returns values of the types `ts'` returns values of
the types `ts`, when they are the same. -/
theorem of_eq {ts' : List d.Ty}
    {x : ExceptT Stuck (StateT σ SetM) (Result (List (DVal d) × Nat))} (he : ts' = ts)
    (h : MemReturnsTypes ts' x) : MemReturnsTypes ts x := he ▸ h

/-- A tail call with memory, once its callee is entered, returns values of
the types `ts` when its callee's body does, on any arguments. -/
theorem tailBody {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem]
    [DialectSignature d] [DialectDenote d (StateT (Memories Mem unit) SetM)]
    {run : Func d → Env d → List (Operation d) →
      ExceptT Stuck (StateT (Memories Mem unit) SetM) (Result (List (DVal d) × Nat))}
    {g : Func d} {args : List (DVal d)} {body : List (Operation d)}
    (h : ∀ args' : List (DVal d), MemReturnsTypes ts (run g (g.bindParams args') body)) :
    MemReturnsTypes ts (Func.tailBody run g args body) := by
  rw [Func.tailBody]
  exact inTail (bind fun a => h a)

end MemReturnsTypes

variable {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem]
  [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d (StateT (Memories Mem unit) SetM)]

/-- A run of ops of `f` with memory returns values of `f`'s result types,
from any memories: the interpreter checks them before it returns. -/
theorem Func.runOps_memReturns (M : Module d) (n : Nat) :
    ∀ (f : Func d) (env : Env d) (os : List (Operation d)),
      MemReturnsTypes f.results (Func.runOps (m := StateT (Memories Mem unit) SetM) M n f env os) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro f env os
    match n, os with
    | 0, _ => simp only [Func.runOps]; exact MemReturnsTypes.exhausted
    | _ + 1, [] => simp only [Func.runOps]; exact MemReturnsTypes.of_stuck
    | k + 1, o :: os =>
      simp only [Func.runOps]
      all_goals repeat' (first
        | (apply MemReturnsTypes.bind; intro _)
        | split
        | exact MemReturnsTypes.of_stuck
        | exact MemReturnsTypes.exhausted
        | exact MemReturnsTypes.ret (by rw [HVector.toDVals_types]; assumption)
        | exact ih _ (by omega) _ _ _
        | exact MemReturnsTypes.tailBody fun _ =>
            MemReturnsTypes.of_eq (by assumption) (ih _ (by omega) _ _ _))

/-! # Running within a module, with memory -/

variable (unit) in
/-- The ops of `f` run within the module `M` with memory: an op that calls
a fixed callee names a definition or declaration accepting the call;
the rule of an op whose callee is picked picks, from any memories, only
symbols that `M` can call on its other operands for its results (#48);
a tail call names, or its rule picks from any memories, only functions
that `M` can tail-call from `f`; from any memories, a terminator that goes to a successor
names one that it has and gives no results, and a terminator that returns
returns values of `f`'s result types. -/
structure Func.MemInModule (M : Module d) (f : Func d) : Prop where
  calls : ∀ b ∈ f.blocks, ∀ o ∈ b.body, isTerminator o.op = false → ∀ s,
    callee? o.op = some (.fixed s) → M.callable (sig o.op) (returnTypes o.op) s = true
  picks : ∀ b ∈ f.blocks, ∀ o ∈ b.body, isTerminator o.op = false →
    callee? o.op = some .picked → ∀ args S s S',
      DialectDenote.pick (m := StateT (Memories Mem unit) SetM) o.op
        (M.callable (sig o.op).tail (returnTypes o.op)) args S (.ok (s, S')) →
          M.callable (sig o.op).tail (returnTypes o.op) s = true
  tails : ∀ b ∈ f.blocks, ∀ o ∈ b.body, isTerminator o.op = true → ∀ s,
    callee? o.op = some (.fixed s) → M.tailTyped (sig o.op) f.results s = true
  tailPicks : ∀ b ∈ f.blocks, ∀ o ∈ b.body, isTerminator o.op = true →
    callee? o.op = some .picked → ∀ args S s S',
      DialectDenote.pick (m := StateT (Memories Mem unit) SetM) o.op
        (M.tailCallable (sig o.op).tail f.results f.resultAttrsAll) args S (.ok (s, S')) →
          M.tailCallable (sig o.op).tail f.results f.resultAttrsAll s = true
  jumps : ∀ b ∈ f.blocks, ∀ o ∈ b.body, isTerminator o.op = true → ∀ args S i S',
    DialectDenote.exit (m := StateT (Memories Mem unit) SetM) o.op args S (.ok (.goto i, S')) →
      i < succCount o.op ∧ returnTypes o.op = []
  returns : ∀ b ∈ f.blocks, ∀ o ∈ b.body, isTerminator o.op = true → ∀ args S S',
    DialectDenote.exit (m := StateT (Memories Mem unit) SetM) o.op args S (.ok (.ret, S')) →
      sig o.op = f.results

end

/-! # Running within a module, at a naming -/

section

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  {N : Type}
  [DecidableEq N] {M : Module d}

variable [DialectEffects d] [DialectMemDenote d] (lay : N → MemLayout)
  (ρ : DialectEffects.Mem d → N) (L : RunItems)

/-- The ops of `f` run within the module `M` with memory, where a run names
the dialect's memory `x` as `ρ x`, whose layout entry is `lay (ρ x)`:
they run within it by the dialect's semantics with memory at that naming. -/
def Func.InModuleAt (M : Module d) (f : Func d) : Prop :=
  letI := DialectMemDenote.denoteAt (d := d) lay ρ L
  f.MemInModule (unitsOf lay) M

/-- A run with memory of a function that starts, at a budget, at a naming:
its entry block's ops, run as a call runs them from the memories the run
starts with, finished. -/
theorem Func.memRuns_enter (M : Module d) (f : Func d)
    (args : HVector toType (f.params.map (·.2))) (n : Nat) {body : List (Operation d)}
    {env : Env d} (hen : f.enter args.toDVals = .ok (body, env)) :
    letI := DialectMemDenote.denoteAt (d := d) lay ρ L
    f.memRuns lay ρ L M args n = (Result.finish Prod.fst
      (runFrom (Func.callOps (m := StateT (Memories N (unitsOf lay)) SetM) M n f args.toDVals body)
        (RunItems.start d lay ρ L))).run := by
  letI := DialectMemDenote.denoteAt (d := d) lay ρ L
  rw [← Func.run_fromState M f args n _ hen]
  exact fromState_fst _ _

/-- A function that runs within its module runs within it with memory,
wherever a run names the dialect's memories, when the exit of each of its
terminators is tied, going where it goes in the set monad and keeping the
memories, and the rule of each of its ops whose callee is picked picks,
with memory at that naming, only symbols that `M` can call, or for a tail
call, tail-call. Its other ops may touch memory. -/
theorem Func.InModule.inModuleAt_of_tied [DialectDenote d SetM] {f : Func d}
    (h : f.InModule M)
    (ht : ∀ b ∈ f.blocks, ∀ o ∈ b.body, isTerminator o.op = true → OpExitLiftsSetM o.op)
    (hp : letI := DialectMemDenote.denoteAt (d := d) lay ρ L
      ∀ b ∈ f.blocks, ∀ o ∈ b.body, isTerminator o.op = false → callee? o.op = some .picked →
        ∀ args S s S', DialectDenote.pick (m := StateT (Memories N (unitsOf lay)) SetM) o.op
          (M.callable (sig o.op).tail (returnTypes o.op)) args S (.ok (s, S')) →
            M.callable (sig o.op).tail (returnTypes o.op) s = true)
    (htp : letI := DialectMemDenote.denoteAt (d := d) lay ρ L
      ∀ b ∈ f.blocks, ∀ o ∈ b.body, isTerminator o.op = true → callee? o.op = some .picked →
        ∀ args S s S', DialectDenote.pick (m := StateT (Memories N (unitsOf lay)) SetM) o.op
          (M.tailCallable (sig o.op).tail f.results f.resultAttrsAll) args S (.ok (s, S')) →
            M.tailCallable (sig o.op).tail f.results f.resultAttrsAll s = true) :
    f.InModuleAt lay ρ L M := by
  letI := DialectMemDenote.denoteAt (d := d) lay ρ L
  have ex : ∀ {op : d.Op} (hlo : OpExitLiftsSetM op) {args : HVector toType (sig op)}
      {S : Memories N (unitsOf lay)} {x : Exit} {S' : Memories N (unitsOf lay)},
      DialectDenote.exit (m := StateT (Memories N (unitsOf lay)) SetM) op args S
        (.ok (x, S')) → DialectDenote.exit (m := SetM) op args (.ok x) := by
    intro op hlo args S x S' hx
    rw [hlo lay ρ L args] at hx
    rcases (SetM.lift_apply _ _ _).1 hx with ⟨_, hc, he⟩ | ⟨_, _, he⟩
    · cases he
      exact hc
    · cases he
  exact ⟨h.calls, hp, h.tails, htp,
    fun b hb o ho hT args _ i _ hx => h.jumps b hb o ho hT args i (ex (ht b hb o ho hT) hx),
    fun b hb o ho hT args _ _ hx => h.returns b hb o ho hT args (ex (ht b hb o ho hT) hx)⟩

/-- A function that runs within its module runs within it with memory,
wherever a run names the memories of a dialect that lifts the set monad. -/
theorem Func.InModule.inModuleAt [DialectDenote d SetM] [LiftsSetM d] {f : Func d}
    (h : f.InModule M) : f.InModuleAt lay ρ L M := by
  refine h.inModuleAt_of_tied lay ρ L (fun _ _ o _ _ => OpLiftsSetM.exit (LiftsSetM.opLifts o.op))
    (fun b hb o ho hT hc args S s S' hs => ?_) fun b hb o ho hT hc args S s S' hs => ?_
  all_goals
    rw [((LiftsSetM.opLifts o.op) lay ρ L args).2.2] at hs
    rcases (SetM.lift_apply _ _ _).1 hs with ⟨_, hs', he⟩ | ⟨_, _, he⟩
    · cases he
      first
        | exact h.picks b hb o ho hT hc args _ hs'
        | exact h.tailPicks b hb o ho hT hc args _ hs'
    · cases he

end

end Koan
