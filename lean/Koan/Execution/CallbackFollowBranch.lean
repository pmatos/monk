import Koan.Execution.CallbackFollow
import Koan.Execution.CallbackExchanges
import Koan.Execution.CallbackRequests
import Koan.Execution.CallbackPath
import Koan.Execution.CallbackBranchAttach

/-!
# The branch of a callback run, with the origin of each waiting declaration

The whole-branch proof of divergence follows the target from configuration to
configuration. A target that requests a declaration leaves its frame for a
waiting declaration, and the pair it resumes after the exchange is in the
guard only through the call that was requested: the pre-argument state and
the calls that reached the phase. A waiting configuration does not keep that
origin, so the branch's pair `CCfg.Branch` carries it as a field, and only
where the pair waits (`CCfg.Origin`).

The choice (recorded on #51 and in the decision page) is (a): the branch
relation accumulates the origin, rather than (b) changing the
configuration of stage 1a to keep it, or (c) adding a clause to
`CCfg.Guard`. Stage 3b leaves `finish` to this stage.

* `CCfg.Origin`: the two frames the call was made from, their operands, the
  `TCallsAt` derivations that reached the request's phases, the frame guard
  at the origin, the acts refinement, and the exchange paths from the
  request to the pair's current phase, at the budgets they start and stop
  at.
* `CCfg.Branch`: a followed pair, plus its origin when it waits, at the
  exchange budgets it starts and stops at.
* `CCfg.Branch.run` and `CCfg.Branch.back`: a pair of frames starts with no
  origin, and a waiting pair goes on with the closed pair when the world
  resumes both calls, carrying the extended origin.
* `CCfg.Origin.returned`: at the first phase of a waiting pair, a world
  that finishes both calls resumes a guarded pair: the whole dispatch of
  each call returns at no fuel, so `Conditions.keeps` at the origin closes
  the guard.
-/

namespace Koan.CallInteraction

open Memory
open Koan.CallbackWorld

variable {N : Type} [DecidableEq N] {lay : N → MemLayout} {d : Dialect} [TyDenote d.Ty]
  [DecidableEq d.Ty] [DialectSignature d] [DialectCall d] [DialectEffects d] [DialectTrace d]
  [TyRefinement d.Ty]
  [DialectDenote d (TraceM (Step (Acts d)) (TraceState N (unitsOf lay)))]

variable {respond : Respond d (TraceM (Step (Acts d)) (TraceState N (unitsOf lay)))}
  {src tgt : Module d} {G : Guarded d N (unitsOf lay)}
  {gate : PhasesAt d N (unitsOf lay)}

/-- The origin of a waiting declaration: the pair of frames the call was
made from, on operands that refine each other, the calls that reached the
request's phases, the frame guard at the origin, and the exchange paths
from the request to the pair's current phase, at the budgets they start
and stop at. -/
def CCfg.Origin {respond : Respond d (TraceM (Step (Acts d)) (TraceState N (unitsOf lay)))}
    (src tgt : Module d) (G : Guarded d N (unitsOf lay))
    (mStart mStop mStart' mStop' : Nat)
    (f : Func d) (env env' : Env d) (o : Operation d) (os : List (Operation d))
    (name : Name) (ts : List d.Ty)
    (phase : CallBoundary d) (s : TraceState N (unitsOf lay))
    (phase' : CallBoundary d) (s' : TraceState N (unitsOf lay)) : Prop :=
  ∃ (args args' : HVector toType (sig o.op)) (s₀ s₀' s₁ s₁' : TraceState N (unitsOf lay))
    (n n' : Nat) (t₀ t₀' : List (Step (Acts d))) (cargs cargs' : HVector toType ts)
    (trace trace' : List (Step (Acts d))),
    env.operands (sig o.op) o.operands = .ok args ∧
    env'.operands (sig o.op) o.operands = .ok args' ∧
    Func.TCallsAt src o args s₀ n name ts cargs 0 t₀ s₁ ∧
    Func.TCallsAt tgt o args' s₀' n' name ts cargs' 0 t₀' s₁' ∧
    G ⟨f, env, o :: os, s₀⟩ ⟨f, env', o :: os, s₀'⟩ ∧
    t₀ ⊑ t₀' ∧
    Koan.CallInteraction.PathToPhase (fun p st => respond src name ts (returnTypes o.op) p st) (enter respond src)
      mStart (.invoke cargs.toDVals) s₁ trace mStop phase s ∧
    Koan.CallInteraction.PathToPhase (fun p st => respond tgt name ts (returnTypes o.op) p st) (enter respond tgt)
      mStart' (.invoke cargs'.toDVals) s₁' trace' mStop' phase' s'
/-- A pair of configurations of the whole-branch proof: a followed pair,
which carries the origin of its call when it waits, at the exchange
budgets it starts and stops at. -/
structure CCfg.Branch {respond : Respond d (TraceM (Step (Acts d)) (TraceState N (unitsOf lay)))}
    (src tgt : Module d) (G : Guarded d N (unitsOf lay))
    (gate : PhasesAt d N (unitsOf lay))
    (mStart mStop mStart' mStop' : Nat)
    (c c' : CCfg d N (unitsOf lay)) : Prop where
  followed : CCfg.Follows (A := Acts d) G gate c c'
  origin : ∀ {f env o os name ts phase s f' env' o' os' name' ts' phase' s'},
    c = .wait f env o os name ts phase s → c' = .wait f' env' o' os' name' ts' phase' s' →
    CCfg.Origin (respond := respond) src tgt G mStart mStop mStart' mStop' f env env' o os name ts
      phase s phase' s'
/-- A pair of frames starts with no origin. -/
theorem CCfg.Branch.run {f env os s f' env' os' s'}
    (hc : CCfg.Follows (A := Acts d) G gate (.run f env os s) (.run f' env' os' s')) :
    CCfg.Branch (respond := respond) src tgt G gate mStart mStop mStart' mStop'
      (.run f env os s) (.run f' env' os' s') where
  followed := hc
  origin := fun h _ => by cases h
/-- A waiting pair goes on with the closed pair when the world resumes
both calls: the new origin's paths are the extended ones. -/
theorem CCfg.Branch.back {f env o os name ts phase s f' env' o' os' name' ts' phase' s'}
    {vs vs' : List (DVal d)} {s₂ s₂' : TraceState N (unitsOf lay)} {k k' : Nat}
    (_hb : CCfg.Branch (respond := respond) src tgt G gate mStart mStop mStart' mStop'
      (.wait f env o os name ts phase s) (.wait f' env' o' os' name' ts' phase' s'))
    (hnew : CCfg.Origin (respond := respond) src tgt G mStart (min k (mStop - 1)) mStart' (min k' (mStop' - 1))
      f env env' o os name ts (.returned vs) s₂ (.returned vs') s₂')
    (hg : CCfg.Guard G gate (.wait f env o os name ts (.returned vs) s₂)
      (.wait f' env' o' os' name' ts' (.returned vs') s₂')) :
    CCfg.Branch (respond := respond) src tgt G gate mStart (min k (mStop - 1)) mStart' (min k' (mStop' - 1))
      (.wait f env o os name ts (.returned vs) s₂)
      (.wait f' env' o' os' name' ts' (.returned vs') s₂') where
  followed := ⟨hg, fun h => by cases h⟩
  origin := fun h1 h2 => by cases h1; cases h2; exact hnew
/-- At the first phase of a waiting pair, a world that finishes both calls
resumes a guarded pair: each call's whole dispatch returns at no fuel, so
the guard closes at the resumed frames by `Conditions.keeps` at the
origin. -/
theorem CCfg.Origin.returned {f : Func d} {env env' : Env d} {o : Operation d}
    {os : List (Operation d)} {name : Name} {ts : List d.Ty}
    {args args' : HVector toType (sig o.op)}
    {s₀ s₀' s₁ s₁' : TraceState N (unitsOf lay)} {n n' : Nat}
    {t₀ t₀' : List (Step (Acts d))} {cargs cargs' : HVector toType ts}
    (operands : env.operands (sig o.op) o.operands = .ok args)
    (operands' : env'.operands (sig o.op) o.operands = .ok args')
    (calls : Func.TCallsAt src o args s₀ n name ts cargs 0 t₀ s₁)
    (calls' : Func.TCallsAt tgt o args' s₀' n' name ts cargs' 0 t₀' s₁')
    (guarded : G ⟨f, env, o :: os, s₀⟩ ⟨f, env', o :: os, s₀'⟩)
    (acts : t₀ ⊑ t₀')
    (hkeeps : Keeps (A := Acts d) (respond := respond) src tgt G)
    (hreg : o.ownsCoreRegion = false) (hT : isTerminator o.op = false)
    {vs vs' : List (DVal d)} {t t' : List (Step (Acts d))}
    {s s' : TraceState N (unitsOf lay)}
    (hfin : respond src name ts (returnTypes o.op) (.invoke cargs.toDVals) s₁
      (.ok (.finish vs, t, s)))
    (hfin' : respond tgt name ts (returnTypes o.op) (.invoke cargs'.toDVals) s₁'
      (.ok (.finish vs', t', s')))
    (hvs : vs.map (·.1) = returnTypes o.op) (hlen : (o.results.map (·.1)).length = vs.length)
    (hvs' : vs'.map (·.1) = returnTypes o.op) (hlen' : (o.results.map (·.1)).length = vs'.length)
    (hfunc : src.func? name = none) (hdecl : src.declares name ts (returnTypes o.op) = true)
    (hfunc' : tgt.func? name = none) (hdecl' : tgt.declares name ts (returnTypes o.op) = true)
    (henv : env.IsRefinedBy env') (hvalues : vs ⊑ vs') (hstate : s ⊑ s') (ht : t ⊑ t') :
    ∃ (c₁ : TCfg d N (unitsOf lay)) (u : List (Step (Acts d))) (F : Nat),
      Next respond src ⟨f, env, o :: os, s₀⟩ c₁ u F ∧
      CCfg.Guard G gate (CCfg.run c₁.f c₁.env c₁.os c₁.s)
        (.run f ((o.results.map (·.1)).zip vs' ++ env') os s') := by
  have hdisp : (dispatch respond src 0 name ts cargs.toDVals (returnTypes o.op)).run
      s₁ (.ok (.ok (.ret (vs, 0)), t, s)) := by
    rw [dispatch_decl (respond := respond) (M := src) hfunc hdecl]
    exact (completed_iff (respond src name ts (returnTypes o.op))
      (fun k => enter respond src k) (n := 0) (by trivial)).2 (.finish hfin)
  have hdisp' : (dispatch respond tgt 0 name ts cargs'.toDVals (returnTypes o.op)).run
      s₁' (.ok (.ok (.ret (vs', 0)), t', s')) := by
    rw [dispatch_decl (respond := respond) (M := tgt) hfunc' hdecl']
    exact (completed_iff (respond tgt name ts (returnTypes o.op))
      (fun k => enter respond tgt k) (n := 0) (by trivial)).2 (.finish hfin')
  have sourceNext : Next respond src ⟨f, env, o :: os, s₀⟩
      ⟨f, (o.results.map (·.1)).zip vs ++ env, os, s⟩ (t₀ ++ t)
      (n - 0 + 0 + 1) :=
    .returned hreg operands hT calls hdisp hvs
      (Env.bind_ok env "an op names a number of results other than it gives" hlen)
  have targetNext : Next respond tgt ⟨f, env', o :: os, s₀'⟩
      ⟨f, (o.results.map (·.1)).zip vs' ++ env', os, s'⟩ (t₀' ++ t')
      (n' - 0 + 0 + 1) :=
    .returned hreg operands' hT calls' hdisp' hvs'
      (Env.bind_ok env' "an op names a number of results other than it gives" hlen')
  obtain ⟨c₁, u, F, hnext, hm, hact, hG⟩ := hkeeps guarded targetNext
    ⟨_, t₀ ++ t, n - 0 + 0 + 1, sourceNext,
      ⟨rfl, rfl, henv.zip_append (o.results.map (·.1)) hvalues, hstate⟩,
      by rw [Step.actsOf_append, Step.actsOf_append]
         exact List.IsRefinedBy.append (Step.actsOf_isRefinedBy acts) (Step.actsOf_isRefinedBy ht)⟩
  exact ⟨c₁, u, F, hnext, .run hm hG⟩

/-- A waiting pair's origin extends across the world's response at its
stop budget: the response and the body at `enter mStop` append to both
paths, whose new stop is `min k (mStop - 1)` and whose endpoint is the
resumed `.returned` wait. -/
theorem CCfg.Origin.extend
    {f : Func d} {env env' : Env d} {o : Operation d} {os : List (Operation d)}
    {name : Name} {ts : List d.Ty}
    {mStart mStop mStart' mStop' : Nat}
    {phase : CallBoundary d} {s : TraceState N (unitsOf lay)}
    {phase' : CallBoundary d} {s' : TraceState N (unitsOf lay)}
    (origin : CCfg.Origin (respond := respond) src tgt G mStart mStop mStart' mStop'
      f env env' o os name ts phase s phase' s')
    {g : Func d} {vs : List (DVal d)} {t₀ : List (Step (Acts d))}
    {sb : TraceState N (unitsOf lay)} {ret : List (DVal d)} {k : Nat}
    {t : List (Step (Acts d))} {s₂ : TraceState N (unitsOf lay)}
    (hresp : respond src name ts (returnTypes o.op) phase s (.ok (.invoke g vs, t₀, sb)))
    (hbody : (enter respond src mStop g vs).run sb (.ok (.ok (.ret (ret, k)), t, s₂)))
    (hm : 0 < mStop)
    {g' : Func d} {vs' : List (DVal d)} {t₀' : List (Step (Acts d))}
    {sb' : TraceState N (unitsOf lay)} {ret' : List (DVal d)} {k' : Nat}
    {t' : List (Step (Acts d))} {s₂' : TraceState N (unitsOf lay)}
    (hresp' : respond tgt name ts (returnTypes o.op) phase' s' (.ok (.invoke g' vs', t₀', sb')))
    (hbody' : (enter respond tgt mStop' g' vs').run sb' (.ok (.ok (.ret (ret', k')), t', s₂')))
    (hm' : 0 < mStop') :
    CCfg.Origin (respond := respond) src tgt G mStart (min k (mStop - 1)) mStart' (min k' (mStop' - 1))
      f env env' o os name ts (.returned ret) s₂ (.returned ret') s₂' := by
  obtain ⟨args, args', s₀, s₀', s₁, s₁', n, n', t₀₀, t₀₀', cargs, cargs', trace, trace',
    hargs, hargs', hcalls, hcalls', hguarded, hacts, path, path'⟩ := origin
  exact ⟨args, args', s₀, s₀', s₁, s₁', n, n', t₀₀, t₀₀', cargs, cargs',
    trace ++ (t₀ ++ (t ++ [])), trace' ++ (t₀' ++ (t' ++ [])),
    hargs, hargs', hcalls, hcalls', hguarded, hacts,
    Koan.CallInteraction.PathToPhase.extend (fun p st => respond src name ts (returnTypes o.op) p st)
      (enter respond src) path hresp hbody hm,
    Koan.CallInteraction.PathToPhase.extend (fun p st => respond tgt name ts (returnTypes o.op) p st)
      (enter respond tgt) path' hresp' hbody' hm'⟩

omit [TyRefinement d.Ty] in
/-- The resumed `.returned` wait shows the stream after the exchange's
trace: the invoke wait's paths split at the response and the body, and
`TGood.Sees.shift` moves the stream and the deadlines to the resumed
wait. -/
theorem CCfg.returnedGood {c₂ : CCfg d N (unitsOf lay)} {T : Nat → Option (Acts d)} {K : Nat → Nat}
    {pre : List (Step (Acts d))}
    (hsplit : ∀ k B, ∃ n mt₁, B ≤ n ∧ c₂.exh respond M n mt₁ ∧
      TGood.Sees T K (k + (Step.actsOf pre).length) (pre ++ mt₁)) :
    TGood (c₂.exh respond M) (Stream.drop T (Step.actsOf pre).length)
      (Stream.dropK K (Step.actsOf pre).length (Step.ticks pre)) := by
  intro k B
  obtain ⟨n, mt₁, hnB, hx, hsees⟩ := hsplit k B
  exact ⟨n, hnB, mt₁, hx, TGood.Sees.shift hsees⟩

end Koan.CallInteraction
