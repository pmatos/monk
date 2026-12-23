import Koan.Execution.CallbackTails
import Koan.Execution.CallbackFrameCall
import Koan.Execution.TraceEnters

/-!
# Configurations and moves of a run with callbacks

The proofs of divergence follow a run _move by move_ (`Koan.Execution.TraceBranch`).
Without callbacks, a configuration is the frame that runs (`TCfg`). With
callbacks, a call to an external declaration suspends its caller while the
world answers, so a configuration is one of three kinds (`CCfg`):

* a frame that runs its ops: the function, its environment, the ops still
  to run and the traced state;
* a declaration that waits for the world's response: the caller's frame and
  call, the declaration's symbol and parameter types, the phase the world
  answers (the call's arguments, or the values a callback returned) and the
  traced state;
* a marked declaration's call that waits for the world inside its own frame
  (#53): the same, with the results' attributes and slots, whose program is
  what is left of the call (`framedCall`) and then the caller.

Its paths at each budget are those of the program from that point
(`CCfg.body`). A configuration goes on to another by a _move_ (`CCfg.Move`):

* from a frame, the moves of a run without callbacks: an op by its own rule,
  a jump, a call or a tail call that enters its callee, and a call whose
  callee returns at the budget `U`; a call of an unmarked declaration,
  which leaves the frame waiting for the world's response to the call's
  arguments; and a call of a marked one, which gives its results their
  slots and enters the declaration's frame (`frame`);
* from a waiting declaration, one response of the world: it finishes the
  call, and the caller goes on with the values it gives; it calls back a
  function of the module, which the move enters; or the callback returns at
  the budget `U`, and the declaration waits for the world's response to the
  values it returned;
* from a framed call, the same three responses (`frameFinish`,
  `frameCallback`, `frameBack`), the world asked only for the results that
  the slots leave to it, and its finish leaving the slots and the frame.

A response takes no fuel of its own. The step of a request is shown by the
response to the call's arguments (`CallbackWorld.markedResponse`), and a
callback that returns has spent at least its terminator's step, so a
waiting declaration's response to a returned callback shows none. So, unlike
a move of `TCfg`, a move may show more steps than its fuel: `finish` and
`callback` from a call's arguments show the request's step with none, and
`request` takes that step of fuel without showing it. A move with no fuel is
not a `TStep`, so the moves become steps of a run over a half-step index,
at which a response takes half a step.
-/

namespace Koan.CallInteraction

open Memory

/-- A configuration of a run with callbacks: a frame that runs its ops, or a
declaration that the first op of its caller's frame calls, waiting for the
world's response at a phase. -/
inductive CCfg (d : Dialect) [TyDenote d.Ty] [DialectSignature d] (N : Type) (w : N → Nat) where
  | run (f : Func d) (env : Env d) (os : List (Operation d)) (s : TraceState N w)
  | wait (f : Func d) (env : Env d) (o : Operation d) (os : List (Operation d)) (name : Name)
      (ts : List d.Ty) (phase : CallBoundary d) (s : TraceState N w)
  | framed (f : Func d) (env : Env d) (o : Operation d) (os : List (Operation d)) (name : Name)
      (ts : List d.Ty) (as : List (List Attr)) (slots : List (Option (DVal d))) (phase : CallBoundary d)
      (s : TraceState N w)

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  {A N : Type} [DecidableEq N] {w : N → Nat} [DialectDenote d (TraceM (Step A) (TraceState N w))]
  (respond : Respond d (TraceM (Step A) (TraceState N w))) (M : Module d)

/-- The traced state of a configuration. -/
def CCfg.state : CCfg d N w → TraceState N w
  | .run _ _ _ s | .wait _ _ _ _ _ _ _ s | .framed _ _ _ _ _ _ _ _ _ s => s

/-- The program from a configuration at the budget `n`: a frame's ops, or
a waiting declaration's exchange with the world, then the rest of its
caller. -/
def CCfg.body : CCfg d N w → Nat → BodyResult d (TraceM (Step A) (TraceState N w))
  | .run f env os _, n => program respond M n f env os
  | .wait f env o os name ts phase _, n =>
    exchange (respond M name ts (returnTypes o.op)) n (fun k _ => enter respond M k) n
      (Nat.le_refl _) phase >>= resume respond M n f env o os name
  | .framed f env o os name ts as slots phase _, n =>
    framedCall respond M n name ts as slots (returnTypes o.op) phase >>= resume respond M n f env o os name

/-- The marked traces of the paths of a configuration's run that run out of
fuel at each budget. -/
def CCfg.exh (c : CCfg d N w) (n : Nat) (mt : List (Step A)) : Prop :=
  ∃ s₁, (c.body respond M n).run c.state (.ok (.ok .fuelExhausted, mt, s₁))

/-- A configuration's run hits UB at the budget `n`, for the reason `r`,
after the marked trace `mt`. -/
def CCfg.ub (c : CCfg d N w) (n : Nat) (r : String) (mt : List (Step A)) : Prop :=
  (c.body respond M n).run c.state (.error (r, mt))

/-- A move from a configuration to the next, after the marked trace `t` and
with `F` steps of fuel. -/
inductive CCfg.Move : CCfg d N w → CCfg d N w → List (Step A) → Nat → Prop
  | denote {f : Func d} {env : Env d} {o : Operation d} {os : List (Operation d)}
      {s s₁ : TraceState N w} {args : HVector toType (sig o.op)}
      {rs : HVector toType (returnTypes o.op)} {t : List (Step A)} :
      o.ownsCoreRegion = false → env.operands (sig o.op) o.operands = .ok args →
      isTerminator o.op = false → callee? o.op = none →
      DialectDenote.denote (m := TraceM (Step A) (TraceState N w)) o.op args s (.ok (rs, t, s₁)) →
      (o.results.map (·.1)).length = rs.toDVals.length →
      CCfg.Move (.run f env (o :: os) s) (.run f ((o.results.map (·.1)).zip rs.toDVals ++ env) os s₁) t 1
  | goto {f : Func d} {env env₁ : Env d} {o : Operation d} {os : List (Operation d)}
      {s s₁ : TraceState N w} {args : HVector toType (sig o.op)} {i : Nat} {t : List (Step A)}
      {b : Block d} :
      o.ownsCoreRegion = false → env.operands (sig o.op) o.operands = .ok args →
      isTerminator o.op = true → os = [] →
      DialectDenote.exit (m := TraceM (Step A) (TraceState N w)) o.op args s (.ok (.goto i, t, s₁)) →
      f.jump env o.succs i = .ok (b, env₁) → callee? o.op = none →
      CCfg.Move (.run f env (o :: os) s) (.run f env₁ b.body s₁) t 1
  | enter {f : Func d} {env : Env d} {o : Operation d} {os : List (Operation d)}
      {s s₁ : TraceState N w} {args : HVector toType (sig o.op)} {δ : Nat} {sym : Name}
      {ts : List d.Ty} {cargs : HVector toType ts} {t₀ : List (Step A)} {g : Func d}
      {body : List (Operation d)} {genv : Env d} {t₁ : List (Step A)} {s₂ : TraceState N w}
      {env₁ : Env d} :
      o.ownsCoreRegion = false → env.operands (sig o.op) o.operands = .ok args →
      isTerminator o.op = false → Func.TCallsAt M o args s δ sym ts cargs 0 t₀ s₁ →
      M.func? sym = some g → g.enter cargs.toDVals = .ok (body, genv) →
      Func.TEnters (Step A) g cargs.toDVals s₁ t₁ s₂ env₁ →
      CCfg.Move (.run f env (o :: os) s) (.run g env₁ body s₂) (t₀ ++ t₁) (δ + 1)
  | tail {f : Func d} {env : Env d} {o : Operation d} {os : List (Operation d)}
      {s s₁ : TraceState N w} {args : HVector toType (sig o.op)} {δ : Nat} {sym : Name}
      {ts : List d.Ty} {cargs : HVector toType ts} {t₀ : List (Step A)} {g : Func d}
      {body : List (Operation d)} {genv : Env d} {t₁ : List (Step A)} {s₂ : TraceState N w}
      {env₁ : Env d} :
      o.ownsCoreRegion = false → env.operands (sig o.op) o.operands = .ok args →
      isTerminator o.op = true → os = [] → Func.TTailsAt M f o args s δ sym ts cargs 0 t₀ s₁ →
      M.func? sym = some g → g.results = f.results → g.enter cargs.toDVals = .ok (body, genv) →
      Func.TTailEnters (Step A) g cargs.toDVals s₁ t₁ s₂ env₁ →
      CCfg.Move (.run f env (o :: os) s) (.run g env₁ body s₂) (t₀ ++ t₁) (δ + 1)
  | ret {f : Func d} {env : Env d} {o : Operation d} {os : List (Operation d)}
      {s s₁ s₂ : TraceState N w} {args : HVector toType (sig o.op)} {δ : Nat} {sym : Name}
      {ts : List d.Ty} {cargs : HVector toType ts} {t₀ : List (Step A)} {g : Func d}
      {U k : Nat} {vs : List (DVal d)} {t : List (Step A)} :
      o.ownsCoreRegion = false → env.operands (sig o.op) o.operands = .ok args →
      isTerminator o.op = false → Func.TCallsAt M o args s δ sym ts cargs 0 t₀ s₁ →
      M.func? sym = some g →
      (enter respond M U g cargs.toDVals).run s₁ (.ok (.ok (.ret (vs, k)), t, s₂)) →
      vs.map (·.1) = returnTypes o.op → (o.results.map (·.1)).length = vs.length →
      CCfg.Move (.run f env (o :: os) s) (.run f ((o.results.map (·.1)).zip vs ++ env) os s₂)
        (t₀ ++ t) (U + δ + 1)
  | request {f : Func d} {env : Env d} {o : Operation d} {os : List (Operation d)}
      {s s₁ : TraceState N w} {args : HVector toType (sig o.op)} {δ : Nat} {sym : Name}
      {ts : List d.Ty} {cargs : HVector toType ts} {t₀ : List (Step A)} :
      o.ownsCoreRegion = false → env.operands (sig o.op) o.operands = .ok args →
      isTerminator o.op = false → Func.TCallsAt M o args s δ sym ts cargs 0 t₀ s₁ →
      M.func? sym = none → M.declares sym ts (returnTypes o.op) = true →
      (∀ e, M.externAt? sym ts (returnTypes o.op) (siteAttrs o.op) = some e → e.marked = false) →
      CCfg.Move (.run f env (o :: os) s) (.wait f env o os sym ts (.invoke cargs.toDVals) s₁) t₀ (δ + 1)
  | frame {f : Func d} {env : Env d} {o : Operation d} {os : List (Operation d)}
      {s s₁ : TraceState N w} {args : HVector toType (sig o.op)} {δ : Nat} {sym : Name}
      {ts : List d.Ty} {cargs : HVector toType ts} {t₀ : List (Step A)} {e : Extern d}
      {slots : List (Option (DVal d))} {t₁ : List (Step A)} {s₂ : TraceState N w}
      {args' : List (DVal d)} {t₂ : List (Step A)} {s₃ : TraceState N w} :
      o.ownsCoreRegion = false → env.operands (sig o.op) o.operands = .ok args →
      isTerminator o.op = false → Func.TCallsAt M o args s δ sym ts cargs 0 t₀ s₁ →
      M.func? sym = none → M.declares sym ts (returnTypes o.op) = true →
      M.externAt? sym ts (returnTypes o.op) (siteAttrs o.op) = some e → e.marked = true →
      resultSlots (m := TraceM (Step A) (TraceState N w))
        (padAttrs (returnTypes o.op).length e.resultAttrs) (returnTypes o.op) s₁ (.ok (slots, t₁, s₂)) →
      enterArgs (m := TraceM (Step A) (TraceState N w)) (Func.paramAttrsAll e.func) cargs.toDVals
        { s₂ with mem := s₂.mem.enter } (.ok (args', t₂, s₃)) →
      CCfg.Move (.run f env (o :: os) s)
        (.framed f env o os sym ts (padAttrs (returnTypes o.op).length e.resultAttrs) slots
          (.invoke (hiddenSlots slots ++ args')) s₃) (t₀ ++ (t₁ ++ t₂)) (δ + 1)
  | finish {f : Func d} {env : Env d} {o : Operation d} {os : List (Operation d)} {name : Name}
      {ts : List d.Ty} {phase : CallBoundary d} {s s₁ : TraceState N w} {vs : List (DVal d)}
      {t : List (Step A)} :
      respond M name ts (returnTypes o.op) phase s (.ok (.finish vs, t, s₁)) →
      vs.map (·.1) = returnTypes o.op → (o.results.map (·.1)).length = vs.length →
      CCfg.Move (.wait f env o os name ts phase s) (.run f ((o.results.map (·.1)).zip vs ++ env) os s₁) t 0
  | callback {f : Func d} {env : Env d} {o : Operation d} {os : List (Operation d)} {name : Name}
      {ts : List d.Ty} {phase : CallBoundary d} {s s₁ : TraceState N w} {g : Func d}
      {vs : List (DVal d)} {t : List (Step A)} {body : List (Operation d)} {genv : Env d}
      {t₁ : List (Step A)} {s₂ : TraceState N w} {env₁ : Env d} :
      respond M name ts (returnTypes o.op) phase s (.ok (.invoke g vs, t, s₁)) →
      g.enter vs = .ok (body, genv) → Func.TEnters (Step A) g vs s₁ t₁ s₂ env₁ →
      CCfg.Move (.wait f env o os name ts phase s) (.run g env₁ body s₂) (t ++ t₁) 0
  | back {f : Func d} {env : Env d} {o : Operation d} {os : List (Operation d)} {name : Name}
      {ts : List d.Ty} {phase : CallBoundary d} {s s₁ s₂ : TraceState N w} {g : Func d}
      {vs ret : List (DVal d)} {t t' : List (Step A)} {U k : Nat} :
      respond M name ts (returnTypes o.op) phase s (.ok (.invoke g vs, t, s₁)) →
      (enter respond M U g vs).run s₁ (.ok (.ok (.ret (ret, k)), t', s₂)) →
      CCfg.Move (.wait f env o os name ts phase s) (.wait f env o os name ts (.returned ret) s₂)
        (t ++ t') (U + 1)
  | frameFinish {f : Func d} {env : Env d} {o : Operation d} {os : List (Operation d)} {name : Name}
      {ts : List d.Ty} {as : List (List Attr)} {slots : List (Option (DVal d))} {phase : CallBoundary d}
      {s s₁ s₂ : TraceState N w} {vs ws : List (DVal d)} {t t' : List (Step A)} :
      respond M name ts (requestedResults (returnTypes o.op) slots) phase s (.ok (.finish vs, t, s₁)) →
      vs.map (·.1) = requestedResults (returnTypes o.op) slots →
      leaveResults (m := TraceM (Step A) (TraceState N w)) as slots (fillSlots slots vs) s₁ (.ok (ws, t', s₂)) →
      ws.map (·.1) = returnTypes o.op → (o.results.map (·.1)).length = ws.length →
      CCfg.Move (.framed f env o os name ts as slots phase s)
        (.run f ((o.results.map (·.1)).zip ws ++ env) os { s₂ with mem := s₂.mem.exit }) (t ++ t') 0
  | frameCallback {f : Func d} {env : Env d} {o : Operation d} {os : List (Operation d)} {name : Name}
      {ts : List d.Ty} {as : List (List Attr)} {slots : List (Option (DVal d))} {phase : CallBoundary d}
      {s s₁ : TraceState N w} {g : Func d} {vs : List (DVal d)} {t : List (Step A)}
      {body : List (Operation d)} {genv : Env d} {t₁ : List (Step A)} {s₂ : TraceState N w} {env₁ : Env d} :
      respond M name ts (requestedResults (returnTypes o.op) slots) phase s (.ok (.invoke g vs, t, s₁)) →
      g.enter vs = .ok (body, genv) → Func.TEnters (Step A) g vs s₁ t₁ s₂ env₁ →
      CCfg.Move (.framed f env o os name ts as slots phase s) (.run g env₁ body s₂) (t ++ t₁) 0
  | frameBack {f : Func d} {env : Env d} {o : Operation d} {os : List (Operation d)} {name : Name}
      {ts : List d.Ty} {as : List (List Attr)} {slots : List (Option (DVal d))} {phase : CallBoundary d}
      {s s₁ s₂ : TraceState N w} {g : Func d} {vs ret : List (DVal d)} {t t' : List (Step A)} {U k : Nat} :
      respond M name ts (requestedResults (returnTypes o.op) slots) phase s (.ok (.invoke g vs, t, s₁)) →
      (enter respond M U g vs).run s₁ (.ok (.ok (.ret (ret, k)), t', s₂)) →
      CCfg.Move (.framed f env o os name ts as slots phase s)
        (.framed f env o os name ts as slots (.returned ret) s₂) (t ++ t') (U + 1)

end Koan.CallInteraction
