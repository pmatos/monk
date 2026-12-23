import Koan.Execution.ExternalCallPlaces
import Koan.Execution.CallPlaces
import Koan.Execution.CallPlacesSet

/-!
# Running a function

The interpreter runs a function of a module, of any dialect: it is written
once, for every dialect (ADR-2026-10-29-2016). It is a definitional
interpreter with fuel (ADR-2026-10-29-2009): a recursive function that
follows the program op by op, and counts its steps against a budget. It
runs each op by the semantics that its dialect gives it, in whatever way
of computing provides the effects that the dialect needs, such as choosing
bits or immediate UB. It adds two effects of its own: a path can be stuck,
when it reaches a case that validation rules out, and an op can call a
function of the module. In the set of the ways a run may end, a run of the
interpreter is a run in the sense of the outcomes: each path ends with a
result, with UB, stuck, or out of fuel.

A run keeps an _environment_: the value of every name it has defined so
far. It starts with the function's parameters bound to the arguments, and
runs the entry block op by op:

* A terminator says where control goes. On `ret` the run returns the
  terminator's operands, any number of them (ADR-2026-10-29-2008). On a
  jump to a successor, it binds the arguments of the block that the
  successor names to the values that the successor passes
  (ADR-2026-10-29-2010), and runs that block.
* A terminator that calls a function, as its dialect says, is a proper
  tail call (ADR-2026-11-09-1553). Its callee must be a function of the
  module whose result types are the caller's. The callee runs in the
  caller's place (`MonadFrame.tail`): the caller's frame is left, which
  frees its stack allocations, before the callee runs in a frame of its
  own, which it keeps: the call that began the chain of tail calls leaves
  it. The callee receives its arguments through their places
  (`Func.tailOps`, #53's stage 3b); its results' places are the chain's
  first call's, which runs them once on what the last callee returns.
  What the callee returns, the caller returns. A tail call
  whose callee is picked when it runs first runs its rule that picks, as a
  call does, and picks only a function of the module of the caller's
  result types whose markers agree with the caller's
  (`Module.tailCallable`); any other pick is UB.
* The interpreter runs only regions of the core's kind: a function's body.
  An op that owns regions of a dialect's kinds runs by its dialect's
  semantics, like any other op, and the interpreter does not enter them.
  What such a region means is its dialect's to say, through the semantics
  of the op instance.
* An op that is not a terminator and calls no function takes its operands
  from the environment, and its dialect's semantics gives its results,
  which join the environment.
* An op that is not a terminator and calls a function, as its dialect
  says, passes its operands to the callee, which the run looks up in the
  module by its symbol. The values that the callee returns are its
  results.
* An op whose callee its dialect marks as picked when it runs (#48, the
  human's ruling of 2026-11-19) first runs its rule that picks
  (`DialectDenote.pick`), which takes the op's step and gives a symbol, or
  UB; the run gives it the module's test of the symbols it can call
  (`Module.callable`). Then, with one more step, the op calls that symbol
  on its operands but the first, as a call of a fixed symbol does.
* A call whose symbol names no function of the module, but an external
  declaration that accepts the call's types, runs by the external-call
  rule (`Koan.Execution.ExtCall`), the human's ruling of 2026-11-21 on #51:
  it takes one step, and the values that the rule gives, of the call's
  result types, are its results. Without a world that rule is UB. A world
  can instead request callbacks. Each executes the selected module function
  on the shared fuel budget before the pending external call resumes.
* Every function runs in a frame of its own, the callee of a call and the
  function that the run starts with alike: the run enters a frame before
  the function's first op and leaves it when the function returns, so that
  the stack allocations of a call are freed when it returns
  (ADR-2026-11-09-1548, the section on the frame effect). A tail callee
  takes its caller's place: its frame replaces its caller's, and the call
  that began the chain leaves it. In a monad with
  no memory, such as the set monad, a frame changes nothing.

Every op takes one step of fuel, the terminator and the call included, and
an op whose callee is picked takes two: its rule's and the call's, a tail
call's included. A
run with no fuel left before an op runs out of fuel. A callee runs on the
steps that its caller has left, and gives back the steps it leaves, so the
caller and all its callees share one budget (ADR-2026-10-29-2009). A run
gives back at most the steps it was given, so every run ends, however deep
its calls go: a run that recurses without end runs out of fuel.

The interpreter checks what it needs in order to take each step, and a
path that fails a check is stuck, with a reason for people. Validation
makes each of these checks of a valid function:

* an operand is defined before the op runs, as the scope rule asks;
* an operand's value has the op's operand type, and an op has as many
  operands as its op instance takes and as many results as it gives;
* a successor names a block of the function, and passes one value of the
  right type for each of that block's arguments;
* a call names a function of the module, or an external declaration
  whose signature accepts the call's operand and result types, which the
  dialect's own validation rule must ask;
* the function has an entry block, which declares no arguments;
* a call passes one value of the right type for each of its callee's
  parameters, and receives values of its own result types, which the
  dialect's own validation rule must ask, as the core rule for `call`
  does;
* an op owns no region of the core's kind: a region inside an op would be
  structured control flow, which is not designed, so validation asks that
  the kind of each region of an op be a dialect's;
* a block ends with a terminator, and nothing follows its terminator.

A terminator may jump only to one of its declared successors. The branch
obligations prove this for `br` and `cond_br`. A returning terminator must
give values of the function's result types, as the core rule for `ret`
requires. A third check holds the
external-call rule: it may give only values of the call's result types.
The core's traced rule proves that property, including
when validation admits calls to declarations. One more condition is no check of its own: a terminator that jumps gives no
results. The interpreter binds none for it, while validation puts them in
scope in the blocks that its block dominates, so a use of one would be
stuck. No core terminator has results. That condition is the dialect's
obligation, not a rule of validation, until exceptions and unwinding are
designed (ADR-2026-11-02-2248).

These checks are not all of validation. The interpreter checks that a value is
defined, not that its definition dominates its use. So a run of a function that
validation rejects may end with an outcome, which means nothing: only a valid
function's runs mean something
(`docs/decisions/koan-ref-command-line.md#koan-ref-run`). No path of a valid
function's run is stuck. That is proved for every function of a module whose
functions are all valid, meet the conditions above on their terminators, and
call only functions of the module, of the types of their calls: jumps, loops,
calls and recursion included, so for every function of every valid core module
(see the sections on progress).

The interpreter's own steps never drop a path. Each step goes on, ends the
path with a result, or ends it stuck; only an op's semantics can branch.
A path is lost only where an op or the external-call rule has no outcome.
The totality obligation rules that out for every op that the interpreter
runs by its own rule: an op that calls no function. The core's external rule has
a traced outcome from every state.
A call runs its callee or the external-call rule.

Effects belong to the dialect, so the interpreter does not change when a
dialect needs a new one. The core dialect's `freeze` chooses bits, and its
divisions and `cond_br` may end with immediate UB, so `koan-ref`'s
exhaustive, scripted and sampled modes run this interpreter in a tree of
choices, which has both effects. The call effect is the one exception,
and it is written once here for every dialect: a dialect says only which
of its ops call which function. In the core dialect, `call @g` calls `@g`.
The frame of a call is the monad's: the interpreter only says where a
call starts and where it returns.
-/

namespace Koan

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty]
  [DialectSignature d] [DialectCall d] {m : Type → Type} [Monad m] [MonadFrame m]
  [DialectDenote d m] [DialectExtCall d m]

/--
Runs the ops `os` of a block of the function `f`, then the blocks that
control goes to, in the environment `env`, with `n` steps of fuel left. It
returns the values that `f` returns, each with its type, and the steps of
fuel it leaves. A call runs the function of the module `M` that it names,
in a frame of its own.

The callee of a call gets the `n` steps that the call leaves, and gives
back `k` of them. The caller goes on with `min k n` steps, which is `k`
(`Func.runOps_left_le`): the minimum only shows Lean that the budget
shrinks, so that the recursion ends.
-/
def Func.runOps (M : Module d) [protocol : CallInteraction d m] : Nat → Func d → Env d → List (Operation d) →
    ExceptT Stuck m (Result (List (DVal d) × Nat))
  | 0, _, _, _ => pure .fuelExhausted
  | _ + 1, _, _, [] => liftExcept (stuck "a block ends without a terminator")
  | n + 1, f, env, o :: os => do
    if o.ownsCoreRegion then
      liftExcept (stuck "an op owns a region of the core's kind, and no rule runs one")
    let args ← liftExcept (env.operands (sig o.op) o.operands)
    if isTerminator o.op then
      if !os.isEmpty then liftExcept (stuck "an op follows the terminator of its block")
      match callee? o.op with
      | none =>
        match ← ExceptT.lift (DialectDenote.exit o.op args) with
        | .ret =>
          if sig o.op = f.results then pure (.ret (args.toDVals, n))
          else liftExcept (stuck "the function returns values of types other than its result types")
        | .goto i =>
          let (b, env') ← liftExcept (f.jump env o.succs i)
          Func.runOps M (protocol := protocol) n f env' b.body
      | some (.fixed s) =>
        match M.func? s with
        | some g =>
          if g.results = f.results then
            let (body, _) ← liftExcept (g.enter args.toDVals)
            Func.tailBody (fun g env os => Func.runOps M (protocol := protocol) n g env os)
              g args.toDVals body
          else liftExcept (stuck s!"@{s} returns values of types other than its caller's result types")
        | none => liftExcept (stuck s!"@{s} is not a function of the module, which a tail call needs")
      | some .picked => do
        let s ← ExceptT.lift
          (DialectDenote.pick o.op (M.tailCallable (sig o.op).tail f.results f.resultAttrsAll) args)
        match n with
        | 0 => pure .fuelExhausted
        | n + 1 =>
        match M.func? s with
        | some g =>
          if g.results = f.results then
            let (body, _) ← liftExcept (g.enter args.tail.toDVals)
            Func.tailBody (fun g env os => Func.runOps M (protocol := protocol) n g env os)
              g args.tail.toDVals body
          else liftExcept (stuck s!"@{s} returns values of types other than its caller's result types")
        | none => liftExcept (stuck s!"@{s} is not a function of the module, which a tail call needs")
    else match callee? o.op with
      | none =>
        let rs ← ExceptT.lift (DialectDenote.denote o.op args)
        let env' ← liftExcept (env.bind (o.results.map (·.1)) rs.toDVals
          "an op names a number of results other than it gives")
        Func.runOps M (protocol := protocol) n f env' os
      | some (.fixed s) =>
        match M.func? s with
        | some g =>
          match ← Func.callWith (fun g env os => Func.runOps M (protocol := protocol) n g env os)
              g args.toDVals with
          | .fuelExhausted => pure .fuelExhausted
          | .ret (vs, k) =>
            if vs.map (·.1) = returnTypes o.op then
              let env' ← liftExcept (env.bind (o.results.map (·.1)) vs
                "an op names a number of results other than it gives")
              Func.runOps M (protocol := protocol) (min k n) f env' os
            else liftExcept (stuck s!"@{s} returns values of types other than its call's result types")
        | none =>
          if M.declares s (sig o.op) (returnTypes o.op) then
            match protocol with
            | .atomic call =>
              let vs ← ExceptT.lift (call s args.toDVals (returnTypes o.op))
              if vs.map (·.1) = returnTypes o.op then
                let env' ← liftExcept (env.bind (o.results.map (·.1)) vs
                  "an op names a number of results other than it gives")
                Func.runOps M (protocol := protocol) n f env' os
              else liftExcept (stuck s!"@{s} gives values of types other than its call's result types")
            | .interact apply =>
              let enter := fun k (_hk : k ≤ n) (target : Func d) (vs : List (DVal d)) =>
                Func.callWith (fun g env os => Func.runOps M (protocol := protocol) k g env os)
                  target vs
              match ← CallInteraction.interactCall apply M s (sig o.op) args.toDVals
                  (returnTypes o.op) (siteAttrs o.op) n enter with
              | .fuelExhausted => pure .fuelExhausted
              | .ret (vs, k) =>
                if vs.map (·.1) = returnTypes o.op then
                  let env' ← liftExcept (env.bind (o.results.map (·.1)) vs
                    "an op names a number of results other than it gives")
                  Func.runOps M (protocol := protocol) (min k n) f env' os
                else liftExcept (stuck s!"@{s} gives values of types other than its call's result types")
          else liftExcept (stuck s!"@{s} is not a function or a declaration of the call's types")
      | some .picked => do
        let s ← ExceptT.lift
          (DialectDenote.pick o.op (M.callable (sig o.op).tail (returnTypes o.op)) args)
        match n with
        | 0 => pure .fuelExhausted
        | n + 1 =>
        match M.func? s with
        | some g =>
          match ← Func.callWith (fun g env os => Func.runOps M (protocol := protocol) n g env os)
              g args.tail.toDVals with
          | .fuelExhausted => pure .fuelExhausted
          | .ret (vs, k) =>
            if vs.map (·.1) = returnTypes o.op then
              let env' ← liftExcept (env.bind (o.results.map (·.1)) vs
                "an op names a number of results other than it gives")
              Func.runOps M (protocol := protocol) (min k n) f env' os
            else liftExcept (stuck s!"@{s} returns values of types other than its call's result types")
        | none =>
          if M.declares s (sig o.op).tail (returnTypes o.op) then
            match protocol with
            | .atomic call =>
              let vs ← ExceptT.lift (call s args.tail.toDVals (returnTypes o.op))
              if vs.map (·.1) = returnTypes o.op then
                let env' ← liftExcept (env.bind (o.results.map (·.1)) vs
                  "an op names a number of results other than it gives")
                Func.runOps M (protocol := protocol) n f env' os
              else liftExcept (stuck s!"@{s} gives values of types other than its call's result types")
            | .interact apply =>
              let enter := fun k (_hk : k ≤ n) (target : Func d) (vs : List (DVal d)) =>
                Func.callWith (fun g env os => Func.runOps M (protocol := protocol) k g env os)
                  target vs
              match ← CallInteraction.interactCall apply M s (sig o.op).tail args.tail.toDVals
                  (returnTypes o.op) (siteAttrs o.op) n enter with
              | .fuelExhausted => pure .fuelExhausted
              | .ret (vs, k) =>
                if vs.map (·.1) = returnTypes o.op then
                  let env' ← liftExcept (env.bind (o.results.map (·.1)) vs
                    "an op names a number of results other than it gives")
                  Func.runOps M (protocol := protocol) (min k n) f env' os
                else liftExcept (stuck s!"@{s} gives values of types other than its call's result types")
          else liftExcept (stuck s!"@{s} is not a function or a declaration of the call's types")
termination_by n _ _ _ => n
decreasing_by
  all_goals first
    | exact Nat.lt_succ_self _
    | exact Nat.lt_succ_of_le (Nat.min_le_right _ _)
    | omega

/-- What a tail call of `g` on the values `args` does once its callee is
entered at its entry block's ops `body`, with the body run as `Func.runOps`
runs it with `n` steps of fuel: in the frame that reuses the caller's, the
values the callee receives, and then its run. -/
abbrev Func.tailOps (M : Module d) [CallInteraction d m] (n : Nat) (g : Func d)
    (args : List (DVal d)) (body : List (Operation d)) :
    ExceptT Stuck m (Result (List (DVal d) × Nat)) :=
  Func.tailBody (fun g env os => Func.runOps M n g env os) g args body

/-- What a call of `g` on the values `args` does once its callee is entered
at its entry block's ops `body`, with the body run as `Func.runOps` runs it
with `n` steps of fuel. -/
abbrev Func.callOps (M : Module d) [CallInteraction d m] (n : Nat) (g : Func d)
    (args : List (DVal d)) (body : List (Operation d)) :
    ExceptT Stuck m (Result (List (DVal d) × Nat)) :=
  Func.callBody (fun g env os => Func.runOps M n g env os) g args body

/--
The run of the function `f` of the module `M` on arguments of its parameter
types, with `fuel` steps of fuel: the entry block's ops, in an environment
that holds the parameters, in a frame of its own. It returns the values
that `f` returns; the steps it leaves matter only to a caller.
-/
def Func.run (M : Module d) (f : Func d) (args : HVector toType (f.params.map (·.2)))
    (fuel : Nat) [interaction : CallInteraction d m] : ExceptT Stuck m (Result (List (DVal d))) := do
  match ← Func.callWith (fun g env os => Func.runOps M fuel g env os) f args.toDVals with
  | .ret (vs, _) => pure (.ret vs)
  | .fuelExhausted => pure .fuelExhausted

/-!
A check made when the spec is built: in the set of the ways a run may end,
the run of a function is a run in the sense of the outcomes, whose
observation is the list of the values it returns.
-/

example [DialectDenote d SetM] (M : Module d) (f : Func d)
    (args : HVector toType (f.params.map (·.2))) (fuel : Nat) : Run (List (DVal d)) :=
  f.run M (m := SetM) args fuel

end Koan
