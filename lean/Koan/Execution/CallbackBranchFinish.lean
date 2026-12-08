import Koan.Execution.CallbackFollowBranch
import Koan.Execution.CallbackPath

/-!
# Finishing a call at any phase of its exchange

A call's `finish` may arrive after callbacks have resumed the exchange.
`CCfg.Origin.returned` handles the request's own phase; with the partial
path to the current phase, `PathToPhase.completed` replays the target's
whole dispatch from the request to that phase, and the world's finish
response completes it, so `Next.returned` holds at the origin. The source
mirrors it with its own path. `Conditions.keeps` at the origin then closes
the guard at the resumed pair, at any phase the branch has reached.
-/

namespace Koan.CallInteraction

open Memory
open Koan.CallbackWorld

variable {N : Type} [DecidableEq N] {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty]
  [DialectSignature d] [DialectCall d] [DialectEffects d] [DialectTrace d]
  [TyRefinement d.Ty] {lay : N → MemLayout}
  [DialectDenote d (TraceM (Step (Acts d)) (TraceState N (unitsOf lay)))]
  {respond : Respond d (TraceM (Step (Acts d)) (TraceState N (unitsOf lay)))}
  {src tgt : Module d} {G : Guarded d N (unitsOf lay)}
  {gate : PhasesAt d N (unitsOf lay)}

/-- At any phase the branch has reached, a world that finishes both calls
resumes a guarded pair: the paths replay the whole dispatch of each call
from the request, and `Conditions.keeps` at the origin closes the
guard. -/
theorem CCfg.Origin.returnedPath {f : Func d} {env env' : Env d} {o : Operation d}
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
    (hkeeps : Keeps (A := Acts (d := d)) (respond := respond) src tgt G)
    (hreg : o.ownsCoreRegion = false) (hT : isTerminator o.op = false)
    {trace trace' : List (Step (Acts d))} {m m' : Nat}
    {phase phase' : CallBoundary d} {s s' : TraceState N (unitsOf lay)}
    (path : PathToPhase (fun p st => respond src name ts (returnTypes o.op) p st)
      (enter respond src) n (.invoke cargs.toDVals) s₁ trace m phase s)
    (path' : PathToPhase (fun p st => respond tgt name ts (returnTypes o.op) p st)
      (enter respond tgt) n' (.invoke cargs'.toDVals) s₁' trace' m' phase' s')
    {vs vs' : List (DVal d)} {t t' : List (Step (Acts d))}
    {after after' : TraceState N (unitsOf lay)}
    (hfin : respond src name ts (returnTypes o.op) phase s (.ok (.finish vs, t, after)))
    (hfin' : respond tgt name ts (returnTypes o.op) phase' s' (.ok (.finish vs', t', after')))
    (hvs : vs.map (·.1) = returnTypes o.op) (hlen : (o.results.map (·.1)).length = vs.length)
    (hvs' : vs'.map (·.1) = returnTypes o.op) (hlen' : (o.results.map (·.1)).length = vs'.length)
    (hfunc : src.func? name = none) (hdecl : src.declares name ts (returnTypes o.op) = true)
    (hfunc' : tgt.func? name = none) (hdecl' : tgt.declares name ts (returnTypes o.op) = true)
    (henv : env.IsRefinedBy env') (hvalues : vs ⊑ vs') (hstate : after ⊑ after')
    (ht : t ⊑ t') (htrace : trace ⊑ trace') :
    ∃ (c₁ : TCfg d N (unitsOf lay)) (u : List (Step (Acts d))) (F : Nat),
      Next respond src ⟨f, env, o :: os, s₀⟩ c₁ u F ∧
      CCfg.Guard G gate (CCfg.run c₁.f c₁.env c₁.os c₁.s)
        (.run f ((o.results.map (·.1)).zip vs' ++ env') os after') := by
  obtain ⟨left, hcomp⟩ := PathToPhase.completed (respond := fun p st =>
    respond src name ts (returnTypes o.op) p st) (enter := enter respond src) path hfin
  obtain ⟨left', hcomp'⟩ := PathToPhase.completed (respond := fun p st =>
    respond tgt name ts (returnTypes o.op) p st) (enter := enter respond tgt) path' hfin'
  have hdisp : (dispatch respond src n name ts cargs.toDVals (returnTypes o.op)).run s₁
      (.ok (.ok (.ret (vs, left)), trace ++ t, after)) := by
    rw [dispatch_decl (respond := respond) (M := src) hfunc hdecl]
    exact (completed_iff (respond := fun p st => respond src name ts (returnTypes o.op) p st)
      (enter := enter respond src) (n := n)
      (out := (Except.ok (Except.ok (Result.ret (vs, left)), trace ++ t, after) :
        CompletedEnd d (Step (Acts d)) (TraceState N (unitsOf lay)))) (by trivial)).2 hcomp
  have hdisp' : (dispatch respond tgt n' name ts cargs'.toDVals (returnTypes o.op)).run s₁'
      (.ok (.ok (.ret (vs', left')), trace' ++ t', after')) := by
    rw [dispatch_decl (respond := respond) (M := tgt) hfunc' hdecl']
    exact (completed_iff (respond := fun p st => respond tgt name ts (returnTypes o.op) p st)
      (enter := enter respond tgt) (n := n')
      (out := (Except.ok (Except.ok (Result.ret (vs', left')), trace' ++ t', after') :
        CompletedEnd d (Step (Acts d)) (TraceState N (unitsOf lay)))) (by trivial)).2 hcomp'
  have sourceNext : Next respond src ⟨f, env, o :: os, s₀⟩
      ⟨f, (o.results.map (·.1)).zip vs ++ env, os, after⟩ (t₀ ++ (trace ++ t))
      (n - 0 + n + 1) :=
    .returned hreg operands hT calls hdisp hvs
      (Env.bind_ok env "an op names a number of results other than it gives" hlen)
  have targetNext : Next respond tgt ⟨f, env', o :: os, s₀'⟩
      ⟨f, (o.results.map (·.1)).zip vs' ++ env', os, after'⟩ (t₀' ++ (trace' ++ t'))
      (n' - 0 + n' + 1) :=
    .returned hreg operands' hT calls' hdisp' hvs'
      (Env.bind_ok env' "an op names a number of results other than it gives" hlen')
  obtain ⟨c₁, u, F, hnext, hm, hact, hG⟩ := hkeeps guarded targetNext
    ⟨_, t₀ ++ (trace ++ t), n - 0 + n + 1, sourceNext,
      ⟨rfl, rfl, henv.zip_append (o.results.map (·.1)) hvalues, hstate⟩,
      by rw [Step.actsOf_append, Step.actsOf_append, Step.actsOf_append,
             Step.actsOf_append]
         exact List.IsRefinedBy.append (Step.actsOf_isRefinedBy acts)
           (List.IsRefinedBy.append (Step.actsOf_isRefinedBy htrace)
             (Step.actsOf_isRefinedBy ht))⟩
  exact ⟨c₁, u, F, hnext, .run hm hG⟩

end Koan.CallInteraction
