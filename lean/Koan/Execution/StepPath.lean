import Koan.Execution.TailsAt
import Koan.Execution.Environment

/-!
# A run of ops, one step at a time

A compiler rewrites a program one function at a time: it simplifies a
callee, inlines it, or passes a defined value where the source passed
poison. Each rewrite is correct when the new code refines the old. The
sections from here to the core dialect's poison obligations prove that
refinement goes through calls: a call on arguments that refine others
refines the call on those others, and replacing a callee by a body that,
run in the new module, refines the old callee refines every caller,
recursion included. So a pass can be
checked one function at a time, and the whole program stays correct.

Those proofs compare two runs path by path: they follow each path of one
run, and find a path of the other that allows it. This section says,
once, every way in which a path of a run of ops goes on from its first
op, so that the proofs need not unfold the interpreter:

* A path that does not end stuck, with fuel left and an op to run, takes
  one of fourteen ways. In each, the op owns no region of the core's kind
  and its operands are found. Then the op is a terminator, the last op of
  its block. With no callee, its exit hits UB, returns, or jumps to a
  block, where the run goes on with one step less. With a callee, it is a
  proper tail call (ADR-2026-11-09-1553): it calls a function of the
  module with the caller's result types, and the path is a path of the
  tail call's hop, with the steps the tail call leaves (`Func.TailsAt`):
  the callee receives its arguments through their places, and its body
  runs on them; or its rule that picks the callee hits UB, or picks a
  symbol with no step left for the call, which runs out of fuel. Or the op
  runs by its own rule, which hits UB, or gives
  results that bind, and the run goes on with one step less; or it calls
  a function, which the run finds in the module and enters, and the
  call, its hooks and its callee's body (`Func.callOps`), hits UB, runs
  out of fuel, or returns values of the call's result types, which bind, and the run goes on with the steps that the
  callee leaves; or it calls an external declaration, which is UB in the
  set monad, a layer with no world (`Koan.Execution.ExtCall`). A call's
  callee is a fixed symbol, or one that the op's rule picks when it runs
  (#48): that rule hits UB, or picks a symbol with no step left for the
  call, which runs out of fuel, or picks one that the run then calls as
  above, with one step less (`Func.CallsAt`).
* A run with no fuel runs out of fuel, and a block with no op left is
  stuck.
* A run that runs out of fuel runs out of fuel with fewer steps too. It
  takes the same path, and runs out sooner. On a call, the callee with
  fewer steps runs out of fuel too, or returns leaving as many fewer
  steps, and the caller then goes on with fewer.
-/

namespace Koan

open SetM

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d SetM]

/-- The ways a path of a run of the ops `o :: os` of `f`, with `n + 1`
steps, goes on, when it does not end stuck. -/
inductive Func.StepPath (M : Module d) (n : Nat) (f : Func d) (env : Env d) (o : Operation d)
    (os : List (Operation d)) : Ev (Except Stuck (Result (List (DVal d) × Nat))) → Prop
  | exitUB {args : HVector toType (sig o.op)} {r : String} :
      o.ownsCoreRegion = false → env.operands (sig o.op) o.operands = .ok args →
      isTerminator o.op = true → os = [] →
      DialectDenote.exit (m := SetM) o.op args (.ub r) → callee? o.op = none →
      Func.StepPath M n f env o os (.ub r)
  | ret {args : HVector toType (sig o.op)} :
      o.ownsCoreRegion = false → env.operands (sig o.op) o.operands = .ok args →
      isTerminator o.op = true → os = [] →
      DialectDenote.exit (m := SetM) o.op args (.ok .ret) → sig o.op = f.results →
      callee? o.op = none → Func.StepPath M n f env o os (.ok (.ok (.ret (args.toDVals, n))))
  | goto {args : HVector toType (sig o.op)} {i : Nat} {b : Block d} {env₁ : Env d} {e} :
      o.ownsCoreRegion = false → env.operands (sig o.op) o.operands = .ok args →
      isTerminator o.op = true → os = [] →
      DialectDenote.exit (m := SetM) o.op args (.ok (.goto i)) →
      f.jump env o.succs i = .ok (b, env₁) → (Func.runOps (m := SetM) M n f env₁ b.body).run e →
      callee? o.op = none → Func.StepPath M n f env o os e
  | tail {args : HVector toType (sig o.op)} {s : Name} {ts : List d.Ty}
      {cargs : HVector toType ts} {n' : Nat} {g : Func d} {body genv} {e} :
      o.ownsCoreRegion = false → env.operands (sig o.op) o.operands = .ok args →
      isTerminator o.op = true → os = [] → Func.TailsAt M f o args n s ts cargs n' →
      M.func? s = some g → g.results = f.results → g.enter cargs.toDVals = .ok (body, genv) →
      (Func.tailOps (m := SetM) M n' g cargs.toDVals body).run e → Func.StepPath M n f env o os e
  | tailPickUB {args : HVector toType (sig o.op)} {r : String} :
      o.ownsCoreRegion = false → env.operands (sig o.op) o.operands = .ok args →
      isTerminator o.op = true → os = [] → callee? o.op = some .picked →
      DialectDenote.pick (m := SetM) o.op (M.tailCallable (sig o.op).tail f.results f.resultAttrsAll) args
        (.ub r) →
      Func.StepPath M n f env o os (.ub r)
  | tailPickExh {args : HVector toType (sig o.op)} {s : Name} :
      o.ownsCoreRegion = false → env.operands (sig o.op) o.operands = .ok args →
      isTerminator o.op = true → os = [] → callee? o.op = some .picked →
      DialectDenote.pick (m := SetM) o.op (M.tailCallable (sig o.op).tail f.results f.resultAttrsAll) args
        (.ok s) → n = 0 →
      Func.StepPath M n f env o os (.ok (.ok .fuelExhausted))
  | denoteUB {args : HVector toType (sig o.op)} {r : String} :
      o.ownsCoreRegion = false → env.operands (sig o.op) o.operands = .ok args →
      isTerminator o.op = false → callee? o.op = none →
      DialectDenote.denote (m := SetM) o.op args (.ub r) → Func.StepPath M n f env o os (.ub r)
  | denote {args : HVector toType (sig o.op)} {rs : HVector toType (returnTypes o.op)} {e} :
      o.ownsCoreRegion = false → env.operands (sig o.op) o.operands = .ok args →
      isTerminator o.op = false → callee? o.op = none →
      DialectDenote.denote (m := SetM) o.op args (.ok rs) →
      (o.results.map (·.1)).length = rs.toDVals.length →
      (Func.runOps (m := SetM) M n f ((o.results.map (·.1)).zip rs.toDVals ++ env) os).run e →
      Func.StepPath M n f env o os e
  | callUB {args : HVector toType (sig o.op)} {s : Name} {ts : List d.Ty}
      {cargs : HVector toType ts} {n' : Nat} {g : Func d} {body genv} {r : String} :
      o.ownsCoreRegion = false → env.operands (sig o.op) o.operands = .ok args →
      isTerminator o.op = false → Func.CallsAt M o args n s ts cargs n' → M.func? s = some g →
      g.enter cargs.toDVals = .ok (body, genv) →
      (Func.callOps (m := SetM) M n' g cargs.toDVals body).run (.ub r) →
      Func.StepPath M n f env o os (.ub r)
  | callExh {args : HVector toType (sig o.op)} {s : Name} {ts : List d.Ty}
      {cargs : HVector toType ts} {n' : Nat} {g : Func d} {body genv} :
      o.ownsCoreRegion = false → env.operands (sig o.op) o.operands = .ok args →
      isTerminator o.op = false → Func.CallsAt M o args n s ts cargs n' → M.func? s = some g →
      g.enter cargs.toDVals = .ok (body, genv) →
      (Func.callOps (m := SetM) M n' g cargs.toDVals body).run (.ok (.ok .fuelExhausted)) →
      Func.StepPath M n f env o os (.ok (.ok .fuelExhausted))
  | callRet {args : HVector toType (sig o.op)} {s : Name} {ts : List d.Ty}
      {cargs : HVector toType ts} {n' : Nat} {g : Func d} {body genv} {vs : List (DVal d)}
      {k : Nat} {e} :
      o.ownsCoreRegion = false → env.operands (sig o.op) o.operands = .ok args →
      isTerminator o.op = false → Func.CallsAt M o args n s ts cargs n' → M.func? s = some g →
      g.enter cargs.toDVals = .ok (body, genv) →
      (Func.callOps (m := SetM) M n' g cargs.toDVals body).run (.ok (.ok (.ret (vs, k)))) →
      vs.map (·.1) = returnTypes o.op → (o.results.map (·.1)).length = vs.length →
      (Func.runOps (m := SetM) M (min k n') f ((o.results.map (·.1)).zip vs ++ env) os).run e →
      Func.StepPath M n f env o os e
  | extUB {args : HVector toType (sig o.op)} {s : Name} {ts : List d.Ty}
      {cargs : HVector toType ts} {n' : Nat} :
      o.ownsCoreRegion = false → env.operands (sig o.op) o.operands = .ok args →
      isTerminator o.op = false → Func.CallsAt M o args n s ts cargs n' → M.func? s = none →
      M.declares s ts (returnTypes o.op) = true →
      Func.StepPath M n f env o os (.ub extCallUB)
  | pickUB {args : HVector toType (sig o.op)} {r : String} :
      o.ownsCoreRegion = false → env.operands (sig o.op) o.operands = .ok args →
      isTerminator o.op = false → callee? o.op = some .picked →
      DialectDenote.pick (m := SetM) o.op (M.callable (sig o.op).tail (returnTypes o.op)) args
        (.ub r) →
      Func.StepPath M n f env o os (.ub r)
  | pickExh {args : HVector toType (sig o.op)} {s : Name} :
      o.ownsCoreRegion = false → env.operands (sig o.op) o.operands = .ok args →
      isTerminator o.op = false → callee? o.op = some .picked →
      DialectDenote.pick (m := SetM) o.op (M.callable (sig o.op).tail (returnTypes o.op)) args
        (.ok s) → n = 0 →
      Func.StepPath M n f env o os (.ok (.ok .fuelExhausted))

end Koan
