import KoanRef.MachineState

/-!
`koan-ref run` runs the spec's interpreter in the state layer over the tree of
choices, from the memories that hold the run's globals, and walks the tree
(`docs/decisions/koan-ref-command-line.md#scripted-and-exhaustive-modes`, the
spec's section on modes with memory). The spec's `Func.runOps` recurses once
per op it runs, through the tree's `bind`, and a call runs its callee inside
the caller's recursion, so the compiled interpreter takes stack for every step
and for every level of calls (pmatos/funk#47). This module is the machine that `koan-ref`
runs instead (`docs/decisions/koan-ref-fast-paths.md#running`):
`Machine.pauseWith` takes the steps of a run in a loop whose recursive calls
are all tail calls, and keeps each function that waits for its callee on an
explicit stack (`Wait`). It stops where the run ends or makes a choice, and
gives what is left after each value of the choice as a state of the
machine, so that the walkers of `KoanRef.RunModes` can follow one path or
every path without stack per step.

Each step of the machine is one case of `Func.runOps`'s definition, or one
step of a call (`Func.callWith`): a call goes through a state of its own
(`Cur.call`), on the arguments it passes; an op whose rule picks its callee
(#48) first runs the rule (`Cur.pk`), then calls the symbol it picks with a
step fewer, as the spec does. A call makes its results' slots in its
caller's frame (`Cur.slot`), pushes what waits for its callee, with those
slots, enters the callee's frame, where the callee receives its arguments
(`Cur.arg`) and runs; when the callee returns, the call gives its results
in the callee's frame (`Cur.leave`), then leaves it. A tail call
(ADR-2026-11-09-1553) goes through states of its own (`Cur.tail`,
`Cur.tpk`): its callee runs in its caller's place, from the memories with
the caller's frame left and a fresh one entered, receives its arguments
there (`Cur.arg`), and pushes nothing, so a chain of tail calls runs in the
stack of its first caller, and the call that began the chain gives its
results once (#53's stages 3b and 3d-3). A run's first function and a
callback that a world makes start the same way, with no caller. The
machine calls the dialect's rules as the spec does, and keeps the values
that the run has defined in `KoanRef.Bindings`, in place of the spec's
list `Env` (`docs/decisions/koan-ref-fast-paths.md#the-bindings-map`).

The machine carries the memories of the run
(`docs/decisions/koan-ref-memory.md#the-modes-run-with-memory`). A state that
runs ops holds the memories they start from, and a tree holds the memories
after each of its paths. A return with no function waiting is seen by a
function `fin` of its values, the steps it leaves and the memories at its
end, after the frame of the run's first function is left. Any other path
that ends drops its memories, and the machine does not leave the frames of
the functions that wait.

`Machine.advance_tree` (`KoanRef.MachineTree`) proves that the machine
computes the spec's tree: a state stands for the spec's tree of what is
left of the run, `Cur.denote` for the function that runs and `kont` for the
functions that wait, each in the spec environment of its bindings
(`Bindings.toEnv`), and what `advance` gives stands for the same tree.
-/

namespace KoanRef.Machine

open Koan Memory

variable {d : Dialect} [TyDenote d.Ty] [DialectSignature d] {ε σ : Type}
  {N : Type} [DecidableEq N] {unit : N → Nat}
  [DecidableEq d.Ty] [DialectCall d] [DialectDenote d (StateT (Memories N unit) (ChoiceTree ε))]

local notation "SM" => StateT (Memories N unit) (ChoiceTree ε)

variable {R : Type}

set_option wf.preprocess false in
/-- The steps of a run from the state `c`, with the functions `st` waiting,
up to the end of the path or its next choice, where a return of the values
`vs` with the memories `S` at its end is seen as `fin vs S`. Its recursive
calls are tail calls. -/
def pauseWith (select : d.Op → Bool) (M : Module d) (fin : List (DVal d) → Nat → Memories N unit → R) :
    Cur d ε (Memories N unit) → List (Wait d) → Pause d ε (Memories N unit) R select
  | .ops 0 _ _ _ _, _ => .stopped (.leaf (.ok (.ok .fuelExhausted)))
  | .ops (_ + 1) _ _ [] _, _ => .stopped (.leaf (.ok (stuck "a block ends without a terminator")))
  | .ops (n + 1) f env (o :: os) S, st =>
    if o.ownsCoreRegion then
      .stopped (.leaf (.ok (stuck "an op owns a region of the core's kind, and no rule runs one")))
    else match env.args (sig o.op) o.operands with
    | .error e => .stopped (.leaf (.ok (.error e)))
    | .ok (args, env) =>
      if isTerminator o.op then
        if !os.isEmpty then .stopped (.leaf (.ok (stuck "an op follows the terminator of its block")))
        else match callee? o.op with
          | none =>
            pauseWith select M fin (.ex n f env o args ((DialectDenote.exit (m := SM) o.op args).run S)) st
          | some (.fixed s) => pauseWith select M fin (.tail n f s args S) st
          | some .picked =>
            pauseWith select M fin (.tpk n f args.tail ((DialectDenote.pick (m := SM) o.op
              (M.tailCallable (sig o.op).tail f.results f.resultAttrsAll) args).run S)) st
      else match callee? o.op with
        | none =>
          if h : select o.op then .operation n f env o os args S st h
          else pauseWith select M fin (.den n f env o os ((DialectDenote.denote (m := SM) o.op args).run S)) st
        | some (.fixed s) => pauseWith select M fin (.call n f env o os s args S) st
        | some .picked =>
          pauseWith select M fin (.pk n f env o os args ((DialectDenote.pick (m := SM) o.op
            (M.callable (sig o.op).tail (returnTypes o.op)) args).run S)) st
  | .call n f env o os s (ts := ts) cargs S, st => match M.func? s with
    | none =>
      if M.declares s ts (returnTypes o.op) then .external ⟨n, f, env, o, os, s⟩ cargs.toDVals S st
      else .stopped (.leaf (.ok (stuck s!"@{s} is not a function or a declaration of the call's types")))
    | some g => match Bindings.enter g cargs with
      | .error e => .stopped (.leaf (.ok (.error e)))
      | .ok (body, _) =>
        pauseWith select M fin (.slot (some ⟨n, f, env, o, os, s⟩) n g body cargs.toDVals
          ((resultSlots (m := SM) g.resultAttrsAll g.results).run S)) st
  | .pk n f env o os args t, st => match t with
    | .pure (s, S) => match n with
      | 0 => .stopped (.leaf (.ok (.ok .fuelExhausted)))
      | n + 1 => pauseWith select M fin (.call n f env o os s args.tail S) st
    | .ub r => .stopped (.leaf (.ub r))
    | .noOutcome e => .stopped (.leaf (.noOutcome e))
    | .choose w c k => .stopped (.choose w c fun b => (.pk n f env o os args (k b), st))
  | .den n f env o os t, st => match t with
    | .pure (rs, S) =>
      match env.bindResults o.results rs
        "an op names a number of results other than it gives" with
      | .ok env' => pauseWith select M fin (.ops n f env' os S) st
      | .error e => .stopped (.leaf (.ok (.error e)))
    | .ub r => .stopped (.leaf (.ub r))
    | .noOutcome e => .stopped (.leaf (.noOutcome e))
    | .choose w c k => .stopped (.choose w c fun b => (.den n f env o os (k b), st))
  | .ex n f env o args t, st => match t with
    | .pure (.ret, S) =>
      if sig o.op = f.results then pauseWith select M fin (.ret args.toDVals n S) st
      else .stopped (.leaf (.ok (stuck "the function returns values of types other than its result types")))
    | .pure (.goto i, S) => match Bindings.jump f env o.succs i with
      | .ok (b, env') => pauseWith select M fin (.ops n f env' b.body S) st
      | .error e => .stopped (.leaf (.ok (.error e)))
    | .ub r => .stopped (.leaf (.ub r))
    | .noOutcome e => .stopped (.leaf (.noOutcome e))
    | .choose w c k => .stopped (.choose w c fun b => (.ex n f env o args (k b), st))
  | .ret vs k S, [] => .stopped (.leaf (.ok (.ok (.ret (fin vs k S)))))
  | .ret vs k S, w :: st =>
    pauseWith select M fin (.leave w k ((leaveResults (m := SM) w.res w.slots vs).run S)) st
  | .tail n f s cargs S, st => match M.func? s with
    | none => .stopped (.leaf (.ok (stuck s!"@{s} is not a function of the module, which a tail call needs")))
    | some g =>
      if g.results = f.results then
        match Bindings.enter g cargs with
        | .error e => .stopped (.leaf (.ok (.error e)))
        | .ok (body, _) => pauseWith select M fin
            (.arg n g body ((enterArgs (m := SM) g.paramAttrsAll cargs.toDVals).run S.exit.enter)) st
      else .stopped (.leaf (.ok (stuck s!"@{s} returns values of types other than its caller's result types")))
  | .tpk n f cargs t, st => match t with
    | .pure (s, S) => match n with
      | 0 => .stopped (.leaf (.ok (.ok .fuelExhausted)))
      | n + 1 => pauseWith select M fin (.tail n f s cargs S) st
    | .ub r => .stopped (.leaf (.ub r))
    | .noOutcome e => .stopped (.leaf (.noOutcome e))
    | .choose w c k => .stopped (.choose w c fun b => (.tpk n f cargs (k b), st))
  | .slot caller n g body args t, st => match t with
    | .pure (slots, S) => pauseWith select M fin
        (.arg n g body ((enterArgs (m := SM) g.paramAttrsAll args).run S.enter))
        (⟨caller, g.resultAttrsAll, slots⟩ :: st)
    | .ub r => .stopped (.leaf (.ub r))
    | .noOutcome e => .stopped (.leaf (.noOutcome e))
    | .choose w c k => .stopped (.choose w c fun b => (.slot caller n g body args (k b), st))
  | .arg n g body t, st => match t with
    | .pure (args, S) => pauseWith select M fin (.ops n g (Bindings.ofEnv (g.bindParams args)) body S) st
    | .ub r => .stopped (.leaf (.ub r))
    | .noOutcome e => .stopped (.leaf (.noOutcome e))
    | .choose w c k => .stopped (.choose w c fun b => (.arg n g body (k b), st))
  | .leave w k t, st => match t with
    | .pure (vs, S) => match w.caller with
      | none => pauseWith select M fin (.ret vs k S.exit) st
      | some fr =>
        if vs.map (·.1) = returnTypes fr.o.op then
          match fr.env.bind fr.o.results vs
            "an op names a number of results other than it gives" with
          | .ok env' => pauseWith select M fin (.ops (min k fr.n) fr.f env' fr.os S.exit) st
          | .error e => .stopped (.leaf (.ok (.error e)))
        else .stopped (.leaf (.ok (stuck s!"@{fr.s} returns values of types other than its call's result types")))
    | .ub r => .stopped (.leaf (.ub r))
    | .noOutcome e => .stopped (.leaf (.noOutcome e))
    | .choose w' c k' => .stopped (.choose w' c fun b => (.leave w k (k' b), st))
termination_by c st => c.weight st
decreasing_by
  all_goals simp only [Cur.weight, Cur.rank, List.length_cons]
  all_goals omega

/-- The ordinary machine stops at declarations and internal choices.
It executes every ordinary operation with its installed memory rule. -/
abbrev pause (M : Module d) (fin : List (DVal d) → Nat → Memories N unit → R) :
    Cur d ε (Memories N unit) → List (Wait d) → Pause d ε (Memories N unit) R :=
  pauseWith (fun _ => false) M fin

/-- The state-and-choice machine in the world-free layer. -/
def advance (M : Module d) (fin : List (DVal d) → Memories N unit → R)
    (c : Cur d ε (Memories N unit)) (st : List (Wait d)) : Stop d ε (Memories N unit) R :=
  (pause M (fun vs _ S => fin vs S) c st).withoutWorld

end KoanRef.Machine
