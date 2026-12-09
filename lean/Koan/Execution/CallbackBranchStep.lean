import Koan.Execution.CallbackFollowBranch
import Koan.Execution.CallbackContracts
import Koan.Execution.CallbackRequests

/-!
# The branch's moves: requesting a declaration

The whole-branch proof follows the target's moves. Where the target's frame
requests a declaration, the source selects a call that reaches the same
phases (`Conditions.select`), and the pair becomes a waiting pair whose
origin records the pre-argument frames, the two calls, and the guard at the
origin. The origin is what the branch carries to the call's `finish`.

This is the first of stage 3c's move lemmas: the remaining moves
(`callback`, `back`, `finish`, `enter`, `tail`, `ret`) and the branch's
assembly follow the same pattern.
-/

namespace Koan.CallbackWorld

open Memory CallInteraction

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d]
  [DialectCall d] [DialectEffects d] [DialectTrace d]
  [TyRefinement d.Ty] {N : Type} [DecidableEq N]
  (lay : N → MemLayout)
  [DialectDenote d (TraceM (Step (Acts d)) (TraceState N (unitsOf lay)))]
  {respond : Respond d (TraceM (Step (Acts d)) (TraceState N (unitsOf lay)))}
  (names : Nat → N) (ρ : DialectEffects.Mem d → N) (items : RunItems)
  (surface : Surface d (DialectTrace.Event d) (DialectTrace.Answer d)) (access : Permissions d)
  {G : Guarded d N (unitsOf lay)} {atCall : ReplacedAt d N (unitsOf lay)}
  {gate : PhasesAt d N (unitsOf lay)} {src tgt : Module d} {rename : Func d → Func d}

/-- A followed pair of frames whose target requests a declaration becomes a
waiting pair of the branch, with the call's origin. The source's call and
the gate at the request are the caller's `Conditions.select` result, which
the branch's assembly derives. -/
theorem CCfg.Branch.stepRequest
    {f : Func d} {env env' : Env d} {o : Operation d} {os : List (Operation d)}
    {s s' : TraceState N (unitsOf lay)}
    (hc : CCfg.Follows (A := Acts d) G gate (.run f env (o :: os) s) (.run f env' (o :: os) s'))
    (_hreg : o.ownsCoreRegion = false) (_hT : isTerminator o.op = false)
    {args args' : HVector toType (sig o.op)}
    (hargs : env.operands (sig o.op) o.operands = .ok args)
    (hargs' : env'.operands (sig o.op) o.operands = .ok args')
    {name : Name} {ts : List d.Ty} {n : Nat} {vs' : HVector toType ts}
    {u' : List (Step (Acts d))} {before' : TraceState N (unitsOf lay)}
    (target : Func.TCallsAt tgt o args' s' n name ts vs' 0 u' before')
    {vs : HVector toType ts} {u : List (Step (Acts d))} {before : TraceState N (unitsOf lay)}
    (calls : Func.TCallsAt src o args s n name ts vs 0 u before)
    (hur : u ⊑ u')
    (hgate : gate name ts (returnTypes o.op) (.invoke vs.toDVals) before
      (.invoke vs'.toDVals) before')
    (_hfunc : src.func? name = none) (_hdecl : src.declares name ts (returnTypes o.op) = true)
    (_hfunc' : tgt.func? name = none) (_hdecl' : tgt.declares name ts (returnTypes o.op) = true)
    (nEx nEx' : Nat) :
    CCfg.Branch (N := N) (lay := lay) (d := d) (respond := respond) src tgt G gate nEx nEx nEx' nEx'
      (.wait f env o os name ts (.invoke vs.toDVals) before)
      (.wait f env' o os name ts (.invoke vs'.toDVals) before') where
  followed := ⟨.wait rfl (CCfg.Guard.run_matched hc.guarded).env rfl rfl rfl rfl hgate,
    fun h => by cases h⟩
  origin := fun h1 h2 => by
    cases h1
    cases h2
    exact ⟨args, args', s, s', before, before', n, n, u, u', vs, vs', [], [],
      hargs, hargs', calls, target, CCfg.Guard.run_guarded hc.guarded, hur,
      Koan.CallInteraction.PathToPhase.refl nEx (.invoke vs.toDVals) before,
      Koan.CallInteraction.PathToPhase.refl nEx' (.invoke vs'.toDVals) before'⟩

end Koan.CallbackWorld
