import KoanRef.Machine

/-!
# What a state of the machine stands for

Each state of the machine (`KoanRef.Machine`) stands for the spec's tree of
what is left of the run: `Cur.denote` for the function that runs, in the
spec environment of its bindings, and `kont` for the functions that wait.
What waits for a function gives its call's results through their places,
from the slots it holds (`leaveRet`), leaves the callee's frame, and
resumes its caller, if a koan op made the call (`Wait.cont`).
`Machine.advance_tree` (`KoanRef.MachineTree`) proves that the machine
computes this tree.
-/

namespace KoanRef.Machine

open Koan Memory

variable {d : Dialect} [TyDenote d.Ty] [DialectSignature d] {ε : Type}
  {N : Type} [DecidableEq N] {unit : N → Nat}
  [DecidableEq d.Ty] [DialectCall d] [DialectDenote d (StateT (Memories N unit) (ChoiceTree ε))]

local notation "SM" => StateT (Memories N unit) (ChoiceTree ε)

/-- The run's paths from a state, each with how it ends and the memories at
its end. -/
abbrev Paths (d : Dialect) [TyDenote d.Ty] (ε σ : Type) :=
  ChoiceTree ε (Except Stuck (Result (List (DVal d) × Nat)) × σ)

/-- What a caller does after its callee's call gives `r`, as the spec
computes it, or nothing when no koan op made the call. -/
def resume {m : Type → Type} [Monad m] [MonadFrame m] [DialectDenote d m]
    [CallInteraction d m] (M : Module d) : Option (Frame d) →
      Result (List (DVal d) × Nat) → ExceptT Stuck m (Result (List (DVal d) × Nat))
  | some fr => afterCall M fr.n fr.f fr.env.toEnv fr.o fr.os fr.s
  | none => pure

/-- The spec's tree of what is left of the run of the function that the
state `c` runs, in the spec's environment of its bindings. -/
def Cur.denote (M : Module d) : Cur d ε (Memories N unit) → Paths d ε (Memories N unit)
  | .ops n f env os S => runAt (Func.runOps M n f env.toEnv os) S
  | .den n f env o os t => t.bind fun p => runAt (afterDenote M n f env.toEnv o os p.1) p.2
  | .ex n f env o args t => t.bind fun p => runAt (afterExit M n f env.toEnv o args p.1) p.2
  | .pk n f env o os args t => t.bind fun p => runAt (afterPick M n f env.toEnv o os args p.1) p.2
  | .call n f env o os s cargs S => runAt (callAt M n f env.toEnv o os s cargs) S
  | .ret vs k S => .pure (.ok (.ret (vs, k)), S)
  | .tail n f s cargs S => runAt (tailAt M n f s cargs) S
  | .tpk n f cargs t => t.bind fun p => runAt (afterTailPick M n f cargs p.1) p.2
  | .slot caller n g body args t => t.bind fun p => runAt
      (inFrame (ExceptT.lift (enterArgs g.paramAttrsAll args) >>= fun a =>
        Func.runOps M n g (g.bindParams a) body >>= leaveRet g.resultAttrsAll p.1) >>=
          resume M caller) p.2
  | .arg n g body t => t.bind fun p => runAt (Func.runOps M n g (g.bindParams p.1) body) p.2
  | .leave w k t => t.bind fun p => runAt (resume M w.caller (.ret (p.1, k))) p.2.exit

/-- What a function that waits does after its callee's path ends with `p`,
as the spec computes it: it gives the call's results, leaves the callee's
frame, then resumes its caller unless the path is stuck. -/
def Wait.cont (M : Module d) (w : Wait d) :
    Except Stuck (Result (List (DVal d) × Nat)) × Memories N unit → Paths d ε (Memories N unit) :=
  fun p => (thenAt (leaveRet (m := SM) w.res w.slots) p).bind fun q =>
    thenAt (resume M w.caller) (q.1, q.2.exit)

/-- What `Func.run` does with what its function gives. -/
def finish {m : Type → Type} [Monad m] :
    Result (List (DVal d) × Nat) → ExceptT Stuck m (Result (List (DVal d)))
  | .ret (vs, _) => pure (.ret vs)
  | .fuelExhausted => pure .fuelExhausted

/-- The spec's tree of the rest of a run whose function that runs has the
paths `x`, with the functions `st` waiting, the innermost first. -/
def kont (M : Module d) : List (Wait d) → Paths d ε (Memories N unit) →
    ChoiceTree ε (Except Stuck (Result (List (DVal d))) × Memories N unit)
  | [], x => x.bind (thenAt finish)
  | w :: st, x => kont M st (x.bind (w.cont M))

variable {R : Type}

/-- How a path ends, from how it ends with the memories at its end, where a
return of the values `vs` with the memories `S` is seen as `fin vs S`. -/
def endWith {σ : Type} (fin : List (DVal d) → σ → R) :
    Except Stuck (Result (List (DVal d))) × σ → Except Stuck (Result R)
  | (.ok (.ret vs), S) => .ok (.ret (fin vs S))
  | (.ok .fuelExhausted, _) => .ok .fuelExhausted
  | (.error e, _) => .error e

omit [DialectSignature d] [DecidableEq d.Ty] [DialectCall d] in
/-- Seeing a return as its values drops the memories. -/
theorem endWith_vals {σ : Type} :
    endWith (d := d) (σ := σ) (fun vs _ => vs) = Prod.fst := by
  funext p
  rcases p with ⟨_ | _ | _, _⟩ <;> rfl

/-- The tree of the rest of a run from a state, where a return of the
values `vs` with the memories `S` at its end is seen as `fin vs S`. -/
def tree (M : Module d) (fin : List (DVal d) → Memories N unit → R) (c : Cur d ε (Memories N unit))
    (st : List (Wait d)) : ChoiceTree ε (Except Stuck (Result R)) :=
  endWith fin <$> kont M st (c.denote M)

/-- The tree of a path that ends at a leaf. -/
def leafTree {α : Type} : ChoiceTree.Leaf ε α → ChoiceTree ε α
  | .ok a => .pure a
  | .ub r => .ub r
  | .noOutcome e => .noOutcome e

/-- The tree that the machine stands for where it stops. -/
def Stop.tree (M : Module d) (fin : List (DVal d) → Memories N unit → R) :
    Stop d ε (Memories N unit) R → ChoiceTree ε (Except Stuck (Result R))
  | .leaf l => leafTree l
  | .choose w c k => .choose w c fun b => Machine.tree M fin (k b).1 (k b).2

end KoanRef.Machine
