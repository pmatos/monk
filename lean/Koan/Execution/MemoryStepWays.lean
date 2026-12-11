import Koan.Execution.MemoryPathsFrom

/-!
# The ways a step with memory goes on

The refinement proofs compare two runs path by path: they follow each path
of one run, and find a path of the other that allows it (the section on a
run of ops, one step at a time). This section says, once, every way in
which a path of a run of ops with memory goes on from its first op, read
from given memories (the section on how a run with memory ends):

* A path that does not end stuck, with fuel left and an op to run, takes
  one of the fourteen ways of a run in the set monad, each from the memories
  that the run starts from. A terminator's exit or an op's rule ends from
  them, in UB or with the memories after it, from which the run goes on;
  an external call is UB with memory too. A
  call runs its callee in a frame: from them with a new frame entered, and
  each return leaves the frame. When the callee returns, the caller goes
  on, with the steps that the callee leaves, from the memories that the
  callee's return ends with. A tail call runs its callee in its caller's
  place: from the memories with the caller's frame left and a fresh one
  entered, which the callee keeps, the callee receives its arguments
  through their places and its ops run on them; each return ends the
  caller's run (ADR-2026-11-09-1553, #53's stage 3b).
* A run with no fuel runs out of fuel, and a block with no op left is
  stuck.

`Koan.Execution.MemoryStepPaths` proves that these are the paths of the
run.
-/

namespace Koan

open SetM Memory

variable {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem]

/-! # The ways a step goes on -/

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d (StateT (Memories Mem unit) SetM)]

/-- The op `o`, on the operands `args`, from the memories `S`, with `n`
steps left after its own, calls the symbol `s` on the arguments `cargs`, of
the types `ts`, with `n'` steps left for the call, from the memories `S₁`:
a callee that `o` names, on its operands, from `S`, with the steps that `o`
leaves; or one that its rule picks, on its operands but the first, from the
memories that the rule ends with, after one more step, the call's
(#48). -/
inductive Func.MemCallsAt (M : Module d) (o : Operation d) (args : HVector toType (sig o.op))
    (S : Memories Mem unit) :
    Nat → Name → (ts : List d.Ty) → HVector toType ts → Nat → Memories Mem unit → Prop
  | fixed {n : Nat} {s : Name} : callee? o.op = some (.fixed s) →
      Func.MemCallsAt M o args S n s (sig o.op) args n S
  | picked {n : Nat} {s : Name} {S₁ : Memories Mem unit} : callee? o.op = some .picked →
      DialectDenote.pick (m := StateT (Memories Mem unit) SetM) o.op
        (M.callable (sig o.op).tail (returnTypes o.op)) args S (.ok (s, S₁)) →
      Func.MemCallsAt M o args S (n + 1) s (sig o.op).tail args.tail n S₁

/-- The tail call `o` of the function `f`, on the operands `args`, from the
memories `S`, with `n` steps left after its own, calls the symbol `s` on
the arguments `cargs`, of the types `ts`, with `n'` steps left for the
callee, from the memories `S₁`: a callee that `o` names, on its operands,
from `S`, with the steps that `o` leaves; or one that its rule picks among
the functions the module can tail-call from `f`, on its operands but the
first, from the memories that the rule ends with, after one more step. -/
inductive Func.MemTailsAt (M : Module d) (f : Func d) (o : Operation d)
    (args : HVector toType (sig o.op)) (S : Memories Mem unit) :
    Nat → Name → (ts : List d.Ty) → HVector toType ts → Nat → Memories Mem unit → Prop
  | fixed {n : Nat} {s : Name} : callee? o.op = some (.fixed s) →
      Func.MemTailsAt M f o args S n s (sig o.op) args n S
  | picked {n : Nat} {s : Name} {S₁ : Memories Mem unit} : callee? o.op = some .picked →
      DialectDenote.pick (m := StateT (Memories Mem unit) SetM) o.op
        (M.tailCallable (sig o.op).tail f.results f.resultAttrsAll) args S (.ok (s, S₁)) →
      Func.MemTailsAt M f o args S (n + 1) s (sig o.op).tail args.tail n S₁

/-- The ways a path of a run with memory of the ops `o :: os` of `f`, with
`n + 1` steps, from the memories `S`, goes on, when it does not end
stuck. -/
inductive Func.MemStepPath (M : Module d) (n : Nat) (f : Func d) (env : Env d) (o : Operation d)
    (os : List (Operation d)) (S : Memories Mem unit) :
    Ev (Except Stuck (Result ((List (DVal d) × Memories Mem unit) × Nat))) → Prop
  | exitUB {args : HVector toType (sig o.op)} {r : String} :
      o.ownsCoreRegion = false → env.operands (sig o.op) o.operands = .ok args →
      isTerminator o.op = true → os = [] →
      DialectDenote.exit (m := StateT (Memories Mem unit) SetM) o.op args S (.ub r) →
      callee? o.op = none → Func.MemStepPath M n f env o os S (.ub r)
  | ret {args : HVector toType (sig o.op)} {S' : Memories Mem unit} :
      o.ownsCoreRegion = false → env.operands (sig o.op) o.operands = .ok args →
      isTerminator o.op = true → os = [] →
      DialectDenote.exit (m := StateT (Memories Mem unit) SetM) o.op args S (.ok (.ret, S')) →
      sig o.op = f.results → callee? o.op = none →
      Func.MemStepPath M n f env o os S (.ok (.ok (.ret ((args.toDVals, S'), n))))
  | goto {args : HVector toType (sig o.op)} {i : Nat} {S' : Memories Mem unit} {b : Block d}
      {env₁ : Env d} {e} :
      o.ownsCoreRegion = false → env.operands (sig o.op) o.operands = .ok args →
      isTerminator o.op = true → os = [] →
      DialectDenote.exit (m := StateT (Memories Mem unit) SetM) o.op args S (.ok (.goto i, S')) →
      f.jump env o.succs i = .ok (b, env₁) → (Func.memOps M n f env₁ b.body S').run e →
      callee? o.op = none → Func.MemStepPath M n f env o os S e
  | tail {args : HVector toType (sig o.op)} {s : Name} {ts : List d.Ty}
      {cargs : HVector toType ts} {n' : Nat} {S₁ : Memories Mem unit} {g : Func d} {body genv}
      {e} :
      o.ownsCoreRegion = false → env.operands (sig o.op) o.operands = .ok args →
      isTerminator o.op = true → os = [] → Func.MemTailsAt M f o args S n s ts cargs n' S₁ →
      M.func? s = some g → g.results = f.results → g.enter cargs.toDVals = .ok (body, genv) →
      (Func.memTail M n' g cargs.toDVals body S₁).run e → Func.MemStepPath M n f env o os S e
  | tailPickUB {args : HVector toType (sig o.op)} {r : String} :
      o.ownsCoreRegion = false → env.operands (sig o.op) o.operands = .ok args →
      isTerminator o.op = true → os = [] → callee? o.op = some .picked →
      DialectDenote.pick (m := StateT (Memories Mem unit) SetM) o.op
        (M.tailCallable (sig o.op).tail f.results f.resultAttrsAll) args S (.ub r) →
      Func.MemStepPath M n f env o os S (.ub r)
  | tailPickExh {args : HVector toType (sig o.op)} {s : Name} {S₁ : Memories Mem unit} :
      o.ownsCoreRegion = false → env.operands (sig o.op) o.operands = .ok args →
      isTerminator o.op = true → os = [] → callee? o.op = some .picked →
      DialectDenote.pick (m := StateT (Memories Mem unit) SetM) o.op
        (M.tailCallable (sig o.op).tail f.results f.resultAttrsAll) args S (.ok (s, S₁)) → n = 0 →
      Func.MemStepPath M n f env o os S (.ok (.ok .fuelExhausted))
  | denoteUB {args : HVector toType (sig o.op)} {r : String} :
      o.ownsCoreRegion = false → env.operands (sig o.op) o.operands = .ok args →
      isTerminator o.op = false → callee? o.op = none →
      DialectDenote.denote (m := StateT (Memories Mem unit) SetM) o.op args S (.ub r) →
      Func.MemStepPath M n f env o os S (.ub r)
  | denote {args : HVector toType (sig o.op)} {rs : HVector toType (returnTypes o.op)}
      {S' : Memories Mem unit} {e} :
      o.ownsCoreRegion = false → env.operands (sig o.op) o.operands = .ok args →
      isTerminator o.op = false → callee? o.op = none →
      DialectDenote.denote (m := StateT (Memories Mem unit) SetM) o.op args S (.ok (rs, S')) →
      (o.results.map (·.1)).length = rs.toDVals.length →
      (Func.memOps M n f ((o.results.map (·.1)).zip rs.toDVals ++ env) os S').run e →
      Func.MemStepPath M n f env o os S e
  | callUB {args : HVector toType (sig o.op)} {s : Name} {ts : List d.Ty}
      {cargs : HVector toType ts} {n' : Nat} {S₁ : Memories Mem unit} {g : Func d} {body genv}
      {r : String} :
      o.ownsCoreRegion = false → env.operands (sig o.op) o.operands = .ok args →
      isTerminator o.op = false → Func.MemCallsAt M o args S n s ts cargs n' S₁ →
      M.func? s = some g → g.enter cargs.toDVals = .ok (body, genv) →
      (Func.memCall M n' g cargs.toDVals body S₁).run (.ub r) → Func.MemStepPath M n f env o os S (.ub r)
  | callExh {args : HVector toType (sig o.op)} {s : Name} {ts : List d.Ty}
      {cargs : HVector toType ts} {n' : Nat} {S₁ : Memories Mem unit} {g : Func d} {body genv} :
      o.ownsCoreRegion = false → env.operands (sig o.op) o.operands = .ok args →
      isTerminator o.op = false → Func.MemCallsAt M o args S n s ts cargs n' S₁ →
      M.func? s = some g → g.enter cargs.toDVals = .ok (body, genv) →
      (Func.memCall M n' g cargs.toDVals body S₁).run (.ok (.ok .fuelExhausted)) →
      Func.MemStepPath M n f env o os S (.ok (.ok .fuelExhausted))
  | callRet {args : HVector toType (sig o.op)} {s : Name} {ts : List d.Ty}
      {cargs : HVector toType ts} {n' : Nat} {S₁ : Memories Mem unit} {g : Func d} {body genv}
      {vs : List (DVal d)} {S' : Memories Mem unit} {k : Nat} {e} :
      o.ownsCoreRegion = false → env.operands (sig o.op) o.operands = .ok args →
      isTerminator o.op = false → Func.MemCallsAt M o args S n s ts cargs n' S₁ →
      M.func? s = some g → g.enter cargs.toDVals = .ok (body, genv) →
      (Func.memCall M n' g cargs.toDVals body S₁).run (.ok (.ok (.ret ((vs, S'), k)))) →
      vs.map (·.1) = returnTypes o.op → (o.results.map (·.1)).length = vs.length →
      (Func.memOps M (min k n') f ((o.results.map (·.1)).zip vs ++ env) os S').run e →
      Func.MemStepPath M n f env o os S e
  | extUB {args : HVector toType (sig o.op)} {s : Name} {ts : List d.Ty}
      {cargs : HVector toType ts} {n' : Nat} {S₁ : Memories Mem unit} :
      o.ownsCoreRegion = false → env.operands (sig o.op) o.operands = .ok args →
      isTerminator o.op = false → Func.MemCallsAt M o args S n s ts cargs n' S₁ →
      M.func? s = none → M.declares s ts (returnTypes o.op) = true →
      Func.MemStepPath M n f env o os S (.ub extCallUB)
  | pickUB {args : HVector toType (sig o.op)} {r : String} :
      o.ownsCoreRegion = false → env.operands (sig o.op) o.operands = .ok args →
      isTerminator o.op = false → callee? o.op = some .picked →
      DialectDenote.pick (m := StateT (Memories Mem unit) SetM) o.op
        (M.callable (sig o.op).tail (returnTypes o.op)) args S (.ub r) →
      Func.MemStepPath M n f env o os S (.ub r)
  | pickExh {args : HVector toType (sig o.op)} {s : Name} {S₁ : Memories Mem unit} :
      o.ownsCoreRegion = false → env.operands (sig o.op) o.operands = .ok args →
      isTerminator o.op = false → callee? o.op = some .picked →
      DialectDenote.pick (m := StateT (Memories Mem unit) SetM) o.op
        (M.callable (sig o.op).tail (returnTypes o.op)) args S (.ok (s, S₁)) → n = 0 →
      Func.MemStepPath M n f env o os S (.ok (.ok .fuelExhausted))

end Koan
