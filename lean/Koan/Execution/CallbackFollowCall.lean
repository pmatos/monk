import Koan.Execution.CallbackFollow
import Koan.Execution.CallbackSites

/-!
# The source follows a whole call that returns

A target's call that returns to its frame, a call of a function of the
module or an exchange with the world that the world finishes, is one step
of the frame to the next program point (`Next.returned`). The source
follows it as a whole (`CCfg.Guard.stepReturned`), as `matchCaller` does
for completed runs. The call's `Site` selects the source's callee and
compares the two dispatches, callbacks included. A source dispatch that hits
UB first allows the target's stream. One that returns gives a candidate
`Next`, and `Keeps` picks the source's continuation in the guard.
-/

namespace Koan.CallInteraction

open Memory

variable {A : Type} {N : Type} [DecidableEq N] {w : N → Nat}
  {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [HRefinement A A] [TyRefinement d.Ty] [DialectDenote d (TraceM (Step A) (TraceState N w))]
  {respond : Respond d (TraceM (Step A) (TraceState N w))} {src tgt : Module d}
  {G : Guarded d N w} {gate : Koan.CallbackWorld.PhasesAt d N w}

/-- A target's call that returns to its frame is followed by a source call
that returns, whose acts the target's refine and whose continuation the
guard holds, or the source allows the target's stream when it hits UB
first. -/
theorem CCfg.Guard.stepReturned (hkeeps : Keeps (A := A) respond src tgt G)
    {f : Func d} {env env' : Env d} {o : Operation d} {os : List (Operation d)}
    {s s' : TraceState N w}
    (hc : CCfg.Guard G gate (.run f env (o :: os) s) (.run f env' (o :: os) s'))
    (admit : ∀ ts rs x, src.callable ts rs x = true → tgt.callable ts rs x = true)
    (hpick : callee? o.op = some .picked →
      OpTracePickMonotone (B := Step A) (σ := TraceState N w) o.op)
    {n : Nat} (site : Site respond src tgt n env env' o s s')
    (hreg : o.ownsCoreRegion = false) {args' : HVector toType (sig o.op)}
    (hargs' : env'.operands (sig o.op) o.operands = .ok args') (hT : isTerminator o.op = false)
    {k : Nat} {sym : Name} {ts : List d.Ty} {vals' : HVector toType ts} {u' : List (Step A)}
    {before' : TraceState N w} (sel' : Func.TCallsAt tgt o args' s' n sym ts vals' k u' before')
    {vs' : List (DVal d)} {left' : Nat} {v' : List (Step A)} {after' : TraceState N w}
    (ret' : (dispatch respond tgt k sym ts vals'.toDVals (returnTypes o.op) (siteAttrs o.op)).run before'
      (.ok (.ok (.ret (vs', left')), v', after')))
    (hty' : vs'.map (·.1) = returnTypes o.op)
    (hlen' : (o.results.map (·.1)).length = vs'.length) (T : Nat → Option A) :
    CCfg.Allows (A := A) respond src (.run f env (o :: os) s) (Stream.cat (Step.actsOf (u' ++ v')) T) ∨
      ∃ (c₁ : TCfg d N w) (t : List (Step A)) (F : Nat), Next respond src ⟨f, env, o :: os, s⟩ c₁ t F ∧
        CCfg.Guard G gate (CCfg.run c₁.f c₁.env c₁.os c₁.s)
          (.run f ((o.results.map (·.1)).zip vs' ++ env') os after') ∧
        Step.actsOf t ⊑ Step.actsOf (u' ++ v') := by
  have matched := hc.run_matched
  obtain ⟨args, hargs, hr⟩ := matched.env.operands hargs'
  have early : ∀ {j : Nat} {r : String} {mt : List (Step A)},
      (program respond src j f env (o :: os)).run s (.error (r, mt)) →
      List.IsRefinedPrefix (Step.actsOf mt) (Step.actsOf (u' ++ v')) →
      CCfg.Allows (A := A) respond src (.run f env (o :: os) s)
        (Stream.cat (Step.actsOf (u' ++ v')) T) :=
    fun h hp => CCfg.Allows.ofUB (M := src) (c := CCfg.run f env (o :: os) s) h
      (Stream.ShowsRefined.of_prefix hp T)
  rcases sel'.source hr matched.s admit hpick with candidate | ⟨picked, r, u, h, pre⟩
  · obtain ⟨vals, u, before, ⟨sel, -, tr, -⟩, localCall⟩ :=
      site args args' hargs hargs' hreg hT k sym ts vals' u' before' sel' candidate
    rcases localCall _ ret' with ub | ⟨m, vs, left, v, after, returned, values, trace, state⟩
    · obtain ⟨j, r, mt, path, refines⟩ := someUB_selected (f := f) (os := os) respond hreg hargs hT sel
        (Step.actsOf_isRefinedBy tr) ub
      exact .inl (early path refines)
    · have hty := (DVals.types_eq_of_isRefinedBy values).trans hty'
      have hlen := hlen'.trans (DVals.length_eq_of_isRefinedBy values).symm
      have both : Step.actsOf (u ++ v) ⊑ Step.actsOf (u' ++ v') := by
        rw [Step.actsOf_append, Step.actsOf_append]
        exact List.IsRefinedBy.append (Step.actsOf_isRefinedBy tr) trace
      have targetNext : Next respond tgt ⟨f, env', o :: os, s'⟩
          ⟨f, (o.results.map (·.1)).zip vs' ++ env', os, after'⟩ (u' ++ v') _ :=
        .returned hreg hargs' hT sel' ret' hty' (Env.bind_ok _ _ hlen')
      have sourceNext : Next respond src ⟨f, env, o :: os, s⟩
          ⟨f, (o.results.map (·.1)).zip vs ++ env, os, after⟩ (u ++ v) _ :=
        .returned hreg hargs hT sel returned hty (Env.bind_ok _ _ hlen)
      obtain ⟨c₁, t₁, F, hnext, hm, hact, hG⟩ :=
        hkeeps hc.run_guarded targetNext
          ⟨_, _, _, sourceNext, ⟨rfl, rfl, matched.env.zip_append _ values, state⟩, both⟩
      exact .inr ⟨c₁, t₁, F, hnext, .run hm hG, hact⟩
  · have hhead : Head respond src 0 f env o os s (.error (r, u)) :=
      .call hreg hargs hT picked (.fault picked h)
    exact .inl (early ((head_iff (M := src) respond (TraceEnd.notStuck_error _ _)).2 hhead)
      (Step.actsOf_isRefinedPrefix (pre.append_right _)))

end Koan.CallInteraction
