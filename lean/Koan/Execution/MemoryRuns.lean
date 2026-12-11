import Koan.Execution.RunStart
import Koan.Memory.FrameLaws
import Koan.Execution.Lawful
import Koan.Execution.LiftAgree

/-!
# Runs with memory

A run with memory is a run of the interpreter in the state layer over the
set monad, by the dialect's semantics with memory at a naming of its
memories, each with its layout entry (the section on memory obligations):
it starts from the memories that hold the run's starting allocations, its
table's globals, outside every call (the section on the memories a run
starts with), and each path that ends carries the memories as they are at
its end. Until observations at the end of a run
are designed ([#233](https://github.com/pmatos/funk/issues/233)), an
observer sees what the run returns and not its memories, so the runs with
memory of a function are runs in the sense of the outcomes, and fuel
monotonicity, progress and refinement speak of them as they speak of runs
in the set monad.

A dialect whose ops touch no memory runs in the state layer by its rules in
the monad below: each op runs by its rule and keeps the memories. That is a
monad morphism, Lean's `StateT.lift`. A run that allocates nothing keeps
the memories it starts from, frames included: a call that allocates
nothing frees nothing when it returns, and a tail call's callee leaves an
empty frame and enters a fresh one (the section on computations that keep the
memories). A dialect whose semantics
with memory is that lift, at every naming, _lifts the set monad_: this ties
its semantics in the set monad to its semantics with memory. The run with
memory of a function of such a dialect is then its run in the set monad,
with the memories it started from; its runs with memory are its runs, and
every theorem about its runs holds of them. The toy, bit and probe
dialects of the tests and their sums lift the set monad by their
definition. The core dialect does not lift it, nor does a sum with it: it
runs its own rules with memory, and only its ops that touch no memory and
read no item of the run are tied, in the sense below
(`docs/decisions/semantics-effects.md#soundness`).

The tie also holds of one op: an op is _tied_ when it runs with memory by
its rule in the set monad and keeps the memories. A dialect lifts the set
monad exactly when every op is tied and what its calls do at the places
of a signature touches no memory, so a dialect can tie each op on its
own, and an op that touches memory can sit beside tied ones. Lifting keeps
choice, and UB, which ends a path in the set monad whatever follows it, so
it maps a rule written once for any monad with those effects to the same
rule in the layer: the core dialect ties those ops so. A dialect that lifts
the set monad lifts the rule of each op whose callee is picked (#48) too.
The exit of one op can be tied alone: a tail call that reads the run's
items to pick its callee is not tied, but its exit is (#54).
-/

namespace Koan

open Memory

/-! # Lifting a monad into the layer -/

variable {m : Type → Type} [Monad m] [LawfulMonad m]

variable (m) in
/-- A computation with no memory, in the state layer: it runs, and keeps the
state. This is a monad morphism, Lean's `StateT.lift`. -/
def MonadMorphism.liftState (σ : Type) :
    MonadMorphism m (StateT σ m) where
  map x := StateT.lift x
  map_pure a := by
    funext s
    simp [StateT.lift, pure, StateT.pure]
  map_bind x f := by
    funext s
    simp [StateT.lift, bind, StateT.bind]
  map_map g x := by
    funext s
    simp [StateT.lift, Functor.map, StateT.map]

/-- Lifting into the layer keeps choice, and keeps UB when UB in the monad
below ends a path whatever follows it. -/
theorem MonadMorphism.liftState_keeps [MonadChoice m] [MonadUB m] (σ : Type)
    (hub : ∀ {α β : Type} (r : String) (f : α → m β), MonadUB.ub r >>= f = MonadUB.ub r) :
    (MonadMorphism.liftState m σ).KeepsChoiceUB where
  choose w := by
    funext s
    show MonadChoice.choose w >>= (fun b => pure (b, s)) =
      (fun b => (b, s)) <$> MonadChoice.choose w
    rw [map_eq_pure_bind]
  chooseNaN e mb := by
    funext s
    show MonadChoice.chooseNaN e mb >>= (fun b => pure (b, s)) =
      (fun b => (b, s)) <$> MonadChoice.chooseNaN e mb
    rw [map_eq_pure_bind]
  ub r := by
    funext s
    exact hub r _

/-- UB in the set monad ends a path whatever follows it. -/
theorem SetM.ub_bind {α β : Type} (r : String) (f : α → SetM β) :
    (MonadUB.ub r : SetM α) >>= f = MonadUB.ub r := by
  funext e
  apply propext
  show ((∃ a, Ev.ok a = .ub r ∧ f a e) ∨ ∃ r', Ev.ub r' = .ub r ∧ e = .ub r') ↔ e = .ub r
  constructor
  · rintro (⟨_, h, _⟩ | ⟨_, h, rfl⟩) <;> cases h
    rfl
  · rintro rfl
    exact .inr ⟨r, rfl, rfl⟩

variable {d : Dialect} [TyDenote d.Ty] [DialectSignature d]

/-- A dialect's semantics in a monad with no memory, in the state layer over
it: each op runs by its rule and keeps the state. -/
@[instance_reducible] def DialectDenote.liftState (σ : Type) [DialectDenote d m] :
    DialectDenote d (StateT σ m) where
  denote op args := StateT.lift (DialectDenote.denote op args)
  exit op args := StateT.lift (DialectDenote.exit op args)
  pick op ok args := StateT.lift (DialectDenote.pick op ok args)
  resultSlot as t := StateT.lift (DialectDenote.resultSlot as t)
  enterArg as t x := StateT.lift (DialectDenote.enterArg as t x)
  leaveResult as t slot x := StateT.lift (DialectDenote.leaveResult as t slot x)

attribute [local instance] DialectDenote.liftState

/-- Lifting into the layer maps each op's semantics to its lifted
semantics. -/
theorem DialectDenote.liftState_mapsDenote (σ : Type) [DialectDenote d m] :
    (MonadMorphism.liftState m σ).MapsDenote (d := d) (n := StateT σ m) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ _ => rfl⟩

omit [DialectSignature d] in
/-- Lifting into the layer maps the external-call rule to its lift. -/
theorem MonadMorphism.liftState_mapsExtCall (σ : Type) [DialectExtCall d m] :
    (MonadMorphism.liftState m σ).MapsExtCall (d := d) (n := StateT σ m) :=
  fun _ _ _ => rfl

omit [Monad m] [LawfulMonad m] in
/-- Two semantics of a dialect in one monad are the same when each op means
the same in both, each terminator goes to the same places, each op picks
its callee alike, and a call does the same at each place of a signature. -/
theorem DialectDenote.ext {a b : DialectDenote d m}
    (hd : ∀ op args, a.denote op args = b.denote op args)
    (he : ∀ op args, a.exit op args = b.exit op args)
    (hp : ∀ op ok args, a.pick op ok args = b.pick op ok args)
    (hs : ∀ as t, a.resultSlot as t = b.resultSlot as t)
    (hn : ∀ as t x, a.enterArg as t x = b.enterArg as t x)
    (hl : ∀ as t s x, a.leaveResult as t s x = b.leaveResult as t s x) : a = b := by
  cases a
  cases b
  congr
  · funext op args
    exact hd op args
  · funext op args
    exact he op args
  · funext op ok args
    exact hp op ok args
  · funext as t
    exact hs as t
  · funext as t x
    exact hn as t x
  · funext as t s x
    exact hl as t s x

/-- A dialect's semantics with memory lifts its semantics in the set monad:
wherever a run names its memories, each op runs by its rule in the set
monad and keeps the memories. This ties the two semantics: its ops touch no
memory, and its runs with memory are its runs. -/
class LiftsSetM (d : Dialect) [TyDenote d.Ty] [DialectSignature d] [DialectEffects d]
    [DialectMemDenote d] [DialectDenote d SetM] : Prop where
  lifts : ∀ {N : Type} [DecidableEq N] (lay : N → MemLayout) (ρ : DialectEffects.Mem d → N) (L :
      RunItems),
    DialectMemDenote.denoteAt lay ρ L =
      DialectDenote.liftState (m := SetM) (Memories N (unitsOf lay))

section

variable [DialectEffects d] [DialectMemDenote d] [DialectDenote d SetM]

/-- The op touches no memory: wherever a run names the dialect's memories,
whatever their entries, it runs with memory by its rule in the set monad
and keeps the memories, as an op that is not a terminator, as a
terminator, and as an op that picks its callee. The tie of one op, so that
each op of a dialect can be tied on its own, and an op that touches memory
can sit beside tied ones. -/
def OpLiftsSetM (op : d.Op) : Prop :=
  ∀ {N : Type} [DecidableEq N] (lay : N → MemLayout) (ρ : DialectEffects.Mem d → N) (L : RunItems),
    letI := DialectMemDenote.denoteAt (d := d) lay ρ L
    ∀ args : HVector toType (sig op),
      DialectDenote.denote (m := StateT (Memories N (unitsOf lay)) SetM) op args =
          StateT.lift (DialectDenote.denote (m := SetM) op args) ∧
        DialectDenote.exit (m := StateT (Memories N (unitsOf lay)) SetM) op args =
          StateT.lift (DialectDenote.exit (m := SetM) op args) ∧
        ∀ ok, DialectDenote.pick (m := StateT (Memories N (unitsOf lay)) SetM) op ok args =
          StateT.lift (DialectDenote.pick (m := SetM) op ok args)

/-- The exit of the op is tied: wherever a run names the dialect's
memories, it goes where it goes in the set monad and keeps the memories. A
tied op's exit is tied; so is a tail call's whose rule that picks its
callee reads the run's items. -/
def OpExitLiftsSetM (op : d.Op) : Prop :=
  ∀ {N : Type} [DecidableEq N] (lay : N → MemLayout) (ρ : DialectEffects.Mem d → N) (L : RunItems),
    letI := DialectMemDenote.denoteAt (d := d) lay ρ L
    ∀ args : HVector toType (sig op),
      DialectDenote.exit (m := StateT (Memories N (unitsOf lay)) SetM) op args =
        StateT.lift (DialectDenote.exit (m := SetM) op args)

/-- A tied op's exit is tied. -/
theorem OpLiftsSetM.exit {op : d.Op} (h : OpLiftsSetM op) : OpExitLiftsSetM op :=
  fun lay ρ L args => (h lay ρ L args).2.1

variable (d) in
/-- What a call does at the places of a signature touches no memory:
wherever a run names the dialect's memories, the slot of a result, the
argument a callee receives and the result a call gives are each their
computation in the set monad, keeping the memories. -/
def HooksLiftSetM : Prop :=
  ∀ {N : Type} [DecidableEq N] (lay : N → MemLayout) (ρ : DialectEffects.Mem d → N) (L : RunItems),
    letI := DialectMemDenote.denoteAt (d := d) lay ρ L
    (∀ as t, DialectDenote.resultSlot (d := d) (m := StateT (Memories N (unitsOf lay)) SetM) as t =
        StateT.lift (DialectDenote.resultSlot (d := d) (m := SetM) as t)) ∧
      (∀ as t x, DialectDenote.enterArg (d := d) (m := StateT (Memories N (unitsOf lay)) SetM) as t x =
        StateT.lift (DialectDenote.enterArg (d := d) (m := SetM) as t x)) ∧
      ∀ as t s x, DialectDenote.leaveResult (d := d) (m := StateT (Memories N (unitsOf lay)) SetM)
        as t s x = StateT.lift (DialectDenote.leaveResult (d := d) (m := SetM) as t s x)

/-- In a dialect that lifts the set monad, every op is tied. -/
theorem LiftsSetM.opLifts [LiftsSetM d] (op : d.Op) : OpLiftsSetM op := by
  intro N _ lay ρ L args
  rw [LiftsSetM.lifts lay ρ L]
  exact ⟨rfl, rfl, fun _ => rfl⟩

/-- In a dialect that lifts the set monad, calls touch no memory at the
places of a signature. -/
theorem LiftsSetM.hooksLift [LiftsSetM d] : HooksLiftSetM d := by
  intro N _ lay ρ L
  rw [LiftsSetM.lifts lay ρ L]
  exact ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- A dialect whose every op is tied, and whose calls touch no memory at
the places of a signature, lifts the set monad. -/
theorem LiftsSetM.ofOpLifts (h : ∀ op : d.Op, OpLiftsSetM op) (hh : HooksLiftSetM d) :
    LiftsSetM d :=
  ⟨fun lay ρ L => DialectDenote.ext (fun op args => (h op lay ρ L args).1)
    (fun op args => (h op lay ρ L args).2.1) (fun op ok args => (h op lay ρ L args).2.2 ok)
    (hh lay ρ L).1 (hh lay ρ L).2.1 (hh lay ρ L).2.2⟩

end

/-! # The runs with memory of a function -/

variable [DecidableEq d.Ty] [DialectCall d] {N : Type} [DecidableEq N] (unit : N → Nat)

omit [DialectCall d] in
/-- A call's body with memory agrees with the body in the set monad when
the callee's bodies agree from settled memories: what the call does at the
places of a signature runs by its lift and keeps the memories. -/
theorem Agrees.callBody [DialectDenote d SetM] {P : Memories N unit → Prop}
    {run : Func d → Env d → List (Operation d) →
      ExceptT Stuck (StateT (Memories N unit) SetM) (Result (List (DVal d) × Nat))}
    {run' : Func d → Env d → List (Operation d) → ExceptT Stuck SetM (Result (List (DVal d) × Nat))}
    {g : Func d} {args : List (DVal d)} {body : List (Operation d)}
    (h : ∀ g env os, Agrees (unit := unit) Memories.Settled (run g env os) (run' g env os)) :
    Agrees P (Func.callBody run g args body) (Func.callBody run' g args body) := by
  have hl := (DialectDenote.liftState_mapsDenote (d := d) (m := SetM) (Memories N unit)).hooks
  rw [Func.callBody, Func.callBody, ← hl.resultSlots]
  refine Agrees.bind (Agrees.lift _) fun slots => Agrees.inFrame ?_
  rw [← hl.enterArgs]
  refine Agrees.bind (Agrees.lift _) fun args' => Agrees.bind (h _ _ _) fun r => ?_
  rcases r with ⟨vs, k⟩ | _
  · show Agrees _ (ExceptT.lift (leaveResults _ _ _) >>= _) (ExceptT.lift (leaveResults _ _ _) >>= _)
    rw [← hl.leaveResults]
    exact Agrees.bind (Agrees.lift _) fun _ => Agrees.pure _
  · exact Agrees.pure _

omit [DialectCall d] [DecidableEq d.Ty] in
/-- What a tail call does with memory agrees, from settled memories, with
what it does in the set monad, when the callee's bodies agree from settled
memories. -/
theorem Agrees.tailBody [DialectDenote d SetM]
    {run : Func d → Env d → List (Operation d) →
      ExceptT Stuck (StateT (Memories N unit) SetM) (Result (List (DVal d) × Nat))}
    {run' : Func d → Env d → List (Operation d) → ExceptT Stuck SetM (Result (List (DVal d) × Nat))}
    {g : Func d} {args : List (DVal d)} {body : List (Operation d)}
    (h : ∀ g env os, Agrees (unit := unit) Memories.Settled (run g env os) (run' g env os)) :
    Agrees Memories.Settled (Func.tailBody run g args body) (Func.tailBody run' g args body) := by
  have hl := (DialectDenote.liftState_mapsDenote (d := d) (m := SetM) (Memories N unit)).hooks
  rw [Func.tailBody, Func.tailBody, ← hl.enterArgs]
  exact Agrees.inTail (Agrees.bind (Agrees.lift _) fun _ => h _ _ _)

omit [DialectCall d] in
/-- A call with memory agrees with the call in the set monad when the
callee's bodies agree from settled memories. -/
theorem Agrees.callWith [DialectDenote d SetM] {P : Memories N unit → Prop}
    {run : Func d → Env d → List (Operation d) →
      ExceptT Stuck (StateT (Memories N unit) SetM) (Result (List (DVal d) × Nat))}
    {run' : Func d → Env d → List (Operation d) → ExceptT Stuck SetM (Result (List (DVal d) × Nat))}
    {g : Func d} {args : List (DVal d)}
    (h : ∀ g env os, Agrees (unit := unit) Memories.Settled (run g env os) (run' g env os)) :
    Agrees P (Func.callWith run g args) (Func.callWith run' g args) := by
  rw [Func.callWith, Func.callWith]
  exact Agrees.bind (Agrees.ofExcept _) fun _ => Agrees.callBody unit h

/-- The run with memory of ops of a dialect whose ops touch no memory
agrees with their run in the set monad, from settled memories: inside a
call, with no allocation in the innermost frame. -/
theorem Func.memOps_agrees [DialectDenote d SetM] (M : Module d) (n : Nat) :
    ∀ (f : Func d) (env : Env d) (os : List (Operation d)),
      Agrees (unit := unit) Memories.Settled
        (Func.runOps (m := StateT (Memories N unit) SetM) M n f env os)
        (Func.runOps (m := SetM) M n f env os) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro f env os
    match n, os with
    | 0, _ => simp only [Func.runOps]; exact Agrees.pure _
    | _ + 1, [] => simp only [Func.runOps]; exact Agrees.ofExcept _
    | k + 1, o :: os =>
      simp only [Func.runOps]
      all_goals repeat' (first
        | exact Agrees.pure _
        | exact Agrees.ofExcept _
        | exact Agrees.lift _
        | exact ih _ (by omega) _ _ _
        | (apply Agrees.callWith; exact fun _ _ _ => ih _ (by omega) _ _ _)
        | (apply Agrees.tailBody; exact fun _ _ _ => ih _ (by omega) _ _ _)
        | refine Agrees.bind ?_ fun _ => ?_
        | contradiction
        | split)

/-- The run with memory of a function of a dialect whose ops touch no
memory is its run in the set monad: it keeps the memories it starts with. -/
theorem Func.memRun_eq [DialectDenote d SetM] (M : Module d) (f : Func d)
    (args : HVector toType (f.params.map (·.2))) (fuel : Nat) (S : Memories N unit) :
    (f.run M (m := StateT (Memories N unit) SetM) args fuel).run S =
      (fun r => (r, S)) <$> (f.run M (m := SetM) args fuel).run := by
  have h : Agrees (unit := unit) (fun _ => True) (f.run M (m := StateT (Memories N unit) SetM) args fuel)
      (f.run M (m := SetM) args fuel) := by
    simp only [Func.run]
    all_goals repeat' (first
      | exact Agrees.pure _
      | exact Agrees.ofExcept _
      | (apply Agrees.callWith; exact fun _ _ _ => Func.memOps_agrees unit M fuel _ _ _)
      | refine Agrees.bind ?_ fun _ => ?_
      | split)
  exact h S trivial

variable [DialectEffects d] [DialectMemDenote d] (lay : N → MemLayout)
  (ρ : DialectEffects.Mem d → N) (L : RunItems)

/-- The runs with memory of the function `f` of the module `M`, where a run
names the dialect's memory `x` as `ρ x`, whose layout entry is `lay (ρ x)`,
and gives the items `L`: its run in the state layer over the set monad, by
the dialect's semantics with memory at that naming, from the memories that
hold `L`'s starting allocations, at each budget, on each argument vector of
its parameter types. An observer sees what it returns. -/
def Func.memRuns (M : Module d) (f : Func d) :
    FuncRuns (HVector toType (f.params.map (·.2))) (List (DVal d)) :=
  letI := DialectMemDenote.denoteAt (d := d) lay ρ L
  fun args fuel => Functor.map (f := SetM) Prod.fst
    ((f.run M (m := StateT (Memories N (unitsOf lay)) SetM) args fuel).run
      (RunItems.start d lay ρ L))

variable [DialectDenote d SetM]

/-- The runs with memory of the functions of a dialect that lifts the set
monad are their runs, at every naming of its memories. -/
theorem Func.memRuns_eq [LiftsSetM d] (M : Module d) (f : Func d) :
    f.memRuns lay ρ L M = f.runs M := by
  funext args fuel
  unfold Func.memRuns
  rw [LiftsSetM.lifts lay ρ L, Func.memRun_eq]
  simp only [Functor.map_map, id_map']
  rfl

/-! # Refinement, with no memory touched -/

variable [LiftsSetM d] [DialectValidation d] [TyPoison d.Ty] [TyRefinement d.Ty]
  [LawfulDialectPoison d]
  {ctx : ModuleContext d} {M : Module d}

/-- Congruence in the callee, with memory: for a lawful dialect whose ops
touch no memory, in a valid module, replacing the body of its function `@g`
with one under which `@g` refines itself with memory refines every function
of the module with memory. It asks what the theorem on runs asks. -/
theorem Func.memRuns_replaceBody_isRefinedBy_of_lawful
    (hrefl : ∀ {t : d.Ty} (v : ⟦t⟧), TyRefinement.IsRefinedBy v v)
    (htrans : ∀ {t : d.Ty} {u v w : ⟦t⟧}, TyRefinement.IsRefinedBy u v →
      TyRefinement.IsRefinedBy v w → TyRefinement.IsRefinedBy u w)
    (hd : HooksDefault d SetM)
    (hM : M.Valid) {g : Func d} (hg : g ∈ M.funcs) (b : Region d)
    (hfin : ∃ L : List (HVector toType (g.params.map (·.2))), ∀ a, a ∈ L)
    (h : g.memRuns lay ρ L M ⊑
      (g.replaceBody g.name b).memRuns lay ρ L (M.replaceBody g.name b))
    {f : Func d} (hf : f ∈ M.funcs) :
    f.memRuns lay ρ L M ⊑ (f.replaceBody g.name b).memRuns lay ρ L (M.replaceBody g.name b) := by
  rw [Func.memRuns_eq, Func.memRuns_eq] at h ⊢
  exact Func.runs_replaceBody_isRefinedBy_of_lawful hrefl htrans hd hM hg b hfin h hf

end Koan
