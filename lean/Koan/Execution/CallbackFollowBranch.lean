import Koan.Execution.CallbackFollow
import Koan.Execution.CallbackExchanges
import Koan.Execution.CallbackRequests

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
  at the origin, and the acts refinement.
* `CCfg.Branch`: a followed pair, plus its origin when it waits.
* `CCfg.Branch.run` and `CCfg.Branch.back`: a pair of frames starts with no
  origin, and a waiting pair keeps its origin across the world's responses.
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
request's phases, and the frame guard at the origin. -/
def CCfg.Origin (src tgt : Module d) (G : Guarded d N (unitsOf lay))
    (f : Func d) (env env' : Env d) (o : Operation d) (os : List (Operation d))
    (name : Name) (ts : List d.Ty) : Prop :=
  ∃ (args args' : HVector toType (sig o.op)) (s₀ s₀' s₁ s₁' : TraceState N (unitsOf lay))
    (n n' : Nat) (t₀ t₀' : List (Step (Acts d))) (cargs cargs' : HVector toType ts),
    env.operands (sig o.op) o.operands = .ok args ∧
    env'.operands (sig o.op) o.operands = .ok args' ∧
    Func.TCallsAt src o args s₀ n name ts cargs 0 t₀ s₁ ∧
    Func.TCallsAt tgt o args' s₀' n' name ts cargs' 0 t₀' s₁' ∧
    G ⟨f, env, o :: os, s₀⟩ ⟨f, env', o :: os, s₀'⟩ ∧
    t₀ ⊑ t₀'

/-- A pair of configurations of the whole-branch proof: a followed pair,
which carries the origin of its call when it waits. -/
structure CCfg.Branch (src tgt : Module d) (G : Guarded d N (unitsOf lay))
    (gate : PhasesAt d N (unitsOf lay))
    (c c' : CCfg d N (unitsOf lay)) : Prop where
  followed : CCfg.Follows (A := Acts d) G gate c c'
  origin : ∀ {f env o os name ts phase s f' env' o' os' name' ts' phase' s'},
    c = .wait f env o os name ts phase s → c' = .wait f' env' o' os' name' ts' phase' s' →
    CCfg.Origin src tgt G f env env' o os name ts

/-- A pair of frames starts with no origin. -/
theorem CCfg.Branch.run {f env os s f' env' os' s'}
    (hc : CCfg.Follows (A := Acts d) G gate (.run f env os s) (.run f' env' os' s')) :
    CCfg.Branch src tgt G gate (.run f env os s) (.run f' env' os' s') where
  followed := hc
  origin := fun h _ => by cases h

/-- A waiting pair keeps its origin across a response of the world. -/
theorem CCfg.Branch.back {f env o os name ts phase s f' env' o' os' name' ts' phase' s'}
    {vs vs' : List (DVal d)} {s₂ s₂' : TraceState N (unitsOf lay)}
    (hb : CCfg.Branch src tgt G gate (.wait f env o os name ts phase s)
      (.wait f' env' o' os' name' ts' phase' s'))
    (hg : CCfg.Guard G gate (.wait f env o os name ts (.returned vs) s₂)
      (.wait f' env' o' os' name' ts' (.returned vs') s₂')) :
    CCfg.Branch src tgt G gate (.wait f env o os name ts (.returned vs) s₂)
      (.wait f' env' o' os' name' ts' (.returned vs') s₂') where
  followed := ⟨hg, fun h => by cases h⟩
  origin := fun h1 h2 => by cases h1; cases h2; exact hb.origin rfl rfl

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

end Koan.CallInteraction
