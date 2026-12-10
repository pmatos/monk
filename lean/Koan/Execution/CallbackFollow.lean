import Koan.Execution.CallbackGuard
import Koan.Execution.CallbackContracts
import Koan.Execution.CallbackControl
import Koan.Execution.TraceFollow

/-!
# The source follows one move of a target's frame

Divergence through callbacks follows the target move by move, and at each
move the source either allows the target's stream or follows with a move of
its own (the analogue of `TCfg.Follows.step` for callbacks). This module
sets up the objects of that proof and proves the two frame moves that run
an op of their own, `denote` and `goto`.

* `CCfg.Allows`: the source allows the stream `T` from a configuration, by
  UB after acts that `T` first shows, refined, or by a stream at every
  budget that `T` refines.
* `CCfg.Follows`: a guarded pair whose frame, when it runs its ops, has the
  monotone rules that `denote` and `goto` need. A waiting pair carries no
  ops.
* `CCfg.Guard.stepDenote` and `CCfg.Guard.stepGoto`: at a guarded pair of
  frames, a nonterminator that runs its own rule and a terminator that
  jumps are followed by a move of the source whose acts the target's
  refine, whose successor pair the guard holds. A source that hits UB
  after a prefix of the target's acts allows the target's stream.

The moves that enter a callee (`enter`, `tail`), request a declaration
(`request`), answer the world (`callback`, `back`, `finish`) or bind a
call's results (`ret`) need the calls and the exchange engines; they are
the next stage's, with the calls and callbacks as black boxes.
-/

namespace Koan.CallInteraction

open Memory

variable {A : Type} {N : Type} [DecidableEq N] {w : N → Nat}
  {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [HRefinement A A] [TyRefinement d.Ty] [DialectDenote d (TraceM (Step A) (TraceState N w))]

/-- The source allows the stream `T` from the configuration `c`: it hits UB
after acts that `T` first shows, refined, or shows at every budget a stream
that `T` refines. -/
def CCfg.Allows (respond : Respond d (TraceM (Step A) (TraceState N w))) (M : Module d)
    (c : CCfg d N w) (T : Nat → Option A) : Prop :=
  (∃ n r mt, c.ub respond M n r mt ∧ Stream.ShowsRefined (Step.actsOf mt) T) ∨
    ∃ S K, TShows (c.exh respond M) S K ∧ Stream.IsRefinedBy S T

omit [TyRefinement d.Ty] in
/-- A configuration's UB after acts that a stream first shows, refined,
allows the stream. -/
theorem CCfg.Allows.ofUB {M : Module d} {c : CCfg d N w} {n : Nat} {r : String}
    {mt : List (Step A)} {T : Nat → Option A} (h : c.ub respond M n r mt)
    (hle : Stream.ShowsRefined (Step.actsOf mt) T) : c.Allows respond M T :=
  Or.inl ⟨n, r, mt, h, hle⟩

/-- A guarded pair whose frame, when it runs its ops, has the rules that
`denote` and `goto` need: every op with no callee is monotone in the traced
layer. A waiting declaration runs no ops. -/
structure CCfg.Follows (G : Guarded d N w) (gate : Koan.CallbackWorld.PhasesAt d N w)
    (c c' : CCfg d N w) : Prop where
  guarded : CCfg.Guard G gate c c'
  ops : ∀ {f env os s}, c = .run f env os s → ∀ o ∈ os, callee? o.op = none →
    OpTraceMonotone (B := Step A) (σ := TraceState N w) o.op

variable {respond : Respond d (TraceM (Step A) (TraceState N w))} {src tgt : Module d}
  {G : Guarded d N w} {gate : Koan.CallbackWorld.PhasesAt d N w}

/-- A nonterminator that runs its own rule is followed by the source's rule,
whose successor pair the guard holds, or the source allows the target's
stream when its rule hits UB first. -/
theorem CCfg.Guard.stepDenote (hkeeps : Keeps (A := A) respond src tgt G)
    (hc : CCfg.Follows (A := A) G gate (.run f env (o :: os) s) (.run f env' (o :: os) s'))
    (hreg : o.ownsCoreRegion = false)
    {args' : HVector toType (sig o.op)}
    (hargs' : env'.operands (sig o.op) o.operands = .ok args')
    (hT : isTerminator o.op = false) (hcn : callee? o.op = none)
    {rs' : HVector toType (returnTypes o.op)} {t' : List (Step A)} {s₁' : TraceState N w}
    (hx' : DialectDenote.denote (m := TraceM (Step A) (TraceState N w)) o.op args' s'
      (.ok (rs', t', s₁')))
    (hlen' : (o.results.map (·.1)).length = rs'.toDVals.length) (T : Nat → Option A) :
    CCfg.Allows (A := A) respond src (.run f env (o :: os) s) (Stream.cat (Step.actsOf t') T) ∨
      ∃ (c₁ : TCfg d N w) (t : List (Step A)) (F : Nat), Next respond src ⟨f, env, o :: os, s⟩ c₁ t F ∧
        CCfg.Guard G gate (CCfg.run c₁.f c₁.env c₁.os c₁.s)
          (.run f ((o.results.map (·.1)).zip rs'.toDVals ++ env') os s₁') ∧
        Step.actsOf t ⊑ Step.actsOf t' := by
  have matched := hc.guarded.run_matched
  obtain ⟨args, hargs, hr⟩ := matched.env.operands hargs'
  have hmo := hc.ops rfl o List.mem_cons_self hcn
  obtain ⟨e, he, hle⟩ := (hmo args args' hr).1 hT s s' matched.s trivial _ hx'
  rcases e with ⟨r, t₀⟩ | ⟨rs, t, s₁⟩
  · have hhead : Head respond src 0 f env o os s (.error (r, t₀)) :=
      .denoteUB hreg hargs hT hcn he
    refine Or.inl ?_
    simpa only [TraceEnd.trace] using
      CCfg.Allows.ofUB (M := src) (c := CCfg.run f env (o :: os) s) (n := 1)
        ((head_iff (M := src) respond (TraceEnd.notStuck_error _ _)).2 hhead)
        (Stream.ShowsRefined.of_prefix (Step.actsOf_isRefinedPrefix hle) T)
  · obtain ⟨hrs, ht, hs₁⟩ := hle
    have hvs := HVector.toDVals_isRefinedBy hrs
    have hlen := hlen'.trans (DVals.length_eq_of_isRefinedBy hvs).symm
    have targetNext : Next respond tgt ⟨f, env', o :: os, s'⟩
        ⟨f, (o.results.map (·.1)).zip rs'.toDVals ++ env', os, s₁'⟩ t' 1 :=
      .denote hreg hargs' hT hcn hx' hlen'
    have sourceNext : Next respond src ⟨f, env, o :: os, s⟩
        ⟨f, (o.results.map (·.1)).zip rs.toDVals ++ env, os, s₁⟩ t 1 :=
      .denote hreg hargs hT hcn he hlen
    obtain ⟨c₁, t₁, F, hnext, hm, hact, hG⟩ :=
      hkeeps (CCfg.Guard.run_guarded hc.guarded) targetNext
        ⟨⟨f, (o.results.map (·.1)).zip rs.toDVals ++ env, os, s₁⟩, t, 1, sourceNext,
          ⟨rfl, rfl, matched.env.zip_append _ hvs, hs₁⟩, Step.actsOf_isRefinedBy ht⟩
    exact .inr ⟨c₁, t₁, F, hnext, .run hm hG, hact⟩

/-- A terminator that jumps is followed by the source's exit, which jumps to
the same block on a refining environment and traced state, or the source
allows the target's stream when its exit hits UB first. -/
theorem CCfg.Guard.stepGoto (hkeeps : Keeps (A := A) respond src tgt G)
    (hc : CCfg.Follows (A := A) G gate (.run f env (o :: os) s) (.run f env' (o :: os) s'))
    (hreg : o.ownsCoreRegion = false)
    {args' : HVector toType (sig o.op)}
    (hargs' : env'.operands (sig o.op) o.operands = .ok args')
    (hT : isTerminator o.op = true) (hos' : os = []) (hcn : callee? o.op = none)
    {i : Nat} {t' : List (Step A)} {s₂' : TraceState N w}
    {b : Block d} {env₁' : Env d}
    (hx' : DialectDenote.exit (m := TraceM (Step A) (TraceState N w)) o.op args' s'
      (.ok (.goto i, t', s₂')))
    (hj' : f.jump env' o.succs i = .ok (b, env₁')) (T : Nat → Option A) :
    CCfg.Allows (A := A) respond src (.run f env (o :: os) s) (Stream.cat (Step.actsOf t') T) ∨
      ∃ (c₁ : TCfg d N w) (t : List (Step A)) (F : Nat), Next respond src ⟨f, env, o :: os, s⟩ c₁ t F ∧
        CCfg.Guard G gate (CCfg.run c₁.f c₁.env c₁.os c₁.s) (.run f env₁' b.body s₂') ∧
        Step.actsOf t ⊑ Step.actsOf t' := by
  have matched := hc.guarded.run_matched
  obtain ⟨args, hargs, hr⟩ := matched.env.operands hargs'
  have hmo := hc.ops rfl o List.mem_cons_self hcn
  obtain ⟨e, he, hle⟩ := (hmo args args' hr).2 hT s s' matched.s _ hx'
  rcases e with ⟨r, t₀⟩ | ⟨x, t, s₁⟩
  · have hhead : Head respond src 0 f env o os s (.error (r, t₀)) :=
      .exitUB hreg hargs hT hos' hcn he
    refine Or.inl ?_
    simpa only [TraceEnd.trace] using
      CCfg.Allows.ofUB (M := src) (c := CCfg.run f env (o :: os) s) (n := 1)
        ((head_iff (M := src) respond (TraceEnd.notStuck_error _ _)).2 hhead)
        (Stream.ShowsRefined.of_prefix (Step.actsOf_isRefinedPrefix hle) T)
  · obtain ⟨rfl, ht, hs₁⟩ := hle
    obtain ⟨env₁, hj, henv₁⟩ := matched.env.jump hj'
    have targetNext : Next respond tgt ⟨f, env', o :: os, s'⟩ ⟨f, env₁', b.body, s₂'⟩ t' 1 :=
      .goto hreg hargs' hT hos' hcn hx' hj'
    have sourceNext : Next respond src ⟨f, env, o :: os, s⟩ ⟨f, env₁, b.body, s₁⟩ t 1 :=
      .goto hreg hargs hT hos' hcn he hj
    obtain ⟨c₁, t₁, F, hnext, hm, hact, hG⟩ :=
      hkeeps (CCfg.Guard.run_guarded hc.guarded) targetNext
        ⟨⟨f, env₁, b.body, s₁⟩, t, 1, sourceNext,
          ⟨rfl, rfl, henv₁, hs₁⟩, Step.actsOf_isRefinedBy ht⟩
    exact .inr ⟨c₁, t₁, F, hnext, .run hm hG, hact⟩

end Koan.CallInteraction
