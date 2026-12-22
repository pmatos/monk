import Koan.Execution.TraceCutCall

/-!
# Truncating a traced run at a tail call

Two cases of `Func.traceOps_cut` (`Koan.Execution.TraceTruncate`). An op
whose rule picks its callee (#48), with no step left for the call, runs out
of fuel after the rule's step.

The tail-call case.
A tail call (ADR-2026-11-09-1553) runs its callee in its caller's place:
its callee's end is its caller's.
A callee that its op names takes the call's step of fuel and goes on in its
callee, one call further along the chain of its ops, so a cut of the
callee's path is a cut of the tail call's one step of fuel later. A callee
that its rule picks (#48) takes two steps of fuel, after the step of its
rule; when the shorter run has no step left for the call, it runs out of
fuel after the rule's step, which a longer path that returns has gone past
with fewer than `j` steps left.
-/

namespace Koan

open Memory

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem] {A : Type}
  [DialectDenote d (TraceM (Step A) (TraceState Mem unit))]
  [DialectExtCall d (TraceM (Step A) (TraceState Mem unit))] {M : Module d} {W : Nat}

/-- A way of ending of the traced layer of marked traces. -/
local notation "End" => TraceEnd (Step A) (TraceState Mem unit) (Except Stuck (Result (List (DVal d) × Nat)))

variable (A) in
/-- With no step left for the call, the rule that picks the callee runs out
of fuel: the path of the run with one step of fuel that ends there cuts each
longer path that goes on after the rule's step and, when it returns, has
shown a step after it and is paced. -/
theorem Func.traceOps_cut_pickExh (hone : OpsOneStep d A (TraceState Mem unit)) (hpos : 0 < W)
    {n j : Nat} {f : Func d} {env : Env d} {o : Operation d} {os : List (Operation d)}
    {s : TraceState Mem unit} {args : HVector toType (sig o.op)} {sym : Name}
    {t₀ : List (Step A)} {s₁ : TraceState Mem unit} {e₁ : End}
    (hargs : env.operands (sig o.op) o.operands = .ok args) (hreg : o.ownsCoreRegion = false)
    (hT : isTerminator o.op = false) (hpc : callee? o.op = some .picked)
    (hs : DialectDenote.pick (m := TraceM (Step A) (TraceState Mem unit)) o.op
      (M.callable (sig o.op).tail (returnTypes o.op)) args s (.ok (sym, t₀, s₁))) (hn : n = 0)
    (hne₁ : TraceEnd.NotStuck e₁) (hp : TraceEnd.RetPaced M W (n + j + 1) (o :: os) (e₁.after t₀))
    (hpos₁ : ∀ vs k t s', e₁ = .ok (.ok (.ret (vs, k)), t, s') → 0 < Step.ticks t) :
    ∃ e, Func.traceOps (Step A) M (n + 1) f env (o :: os) s e ∧
      e.Cut M W j (n + 1) (o :: os) (e₁.after t₀) := by
  subst hn
  rw [Nat.zero_add] at hp
  exact ⟨_, (Func.tStepPath_iff (TraceEnd.notStuck_ok _ _ _)).2 (.pickExh hreg hargs hT hpc hs rfl),
    TraceEnd.Cut.pickExh hpos (Module.callHead?_picked os hpc) (hone.2.2 _ _ _ _ _ hs) hne₁ hp
      hpos₁⟩

variable (A) in
/-- A path of a tail call with `j` more steps of fuel that is not stuck is
cut to a path of the run with `n + 1`, from the same environment and traced
state, when each run at a smaller budget is cut so (`ih`), every path of
every op shows exactly one step and `W` exceeds the length of every chain
of calls of the module by at least two. -/
theorem Func.traceOps_cut_tail (hooks : HooksNoStep A (TraceState Mem unit) d)
    (hone : OpsOneStep d A (TraceState Mem unit))
    (hW : ∀ os c, M.CallChain os c → c + 2 ≤ W) (hpos : 0 < W) {n j : Nat}
    (ih : ∀ m < n + 1, ∀ (j : Nat) (f : Func d) (env : Env d) (os : List (Operation d))
      (s : TraceState Mem unit) (e' : End), Func.traceOps (Step A) M (m + j) f env os s e' →
      TraceEnd.NotStuck e' → ∃ e, Func.traceOps (Step A) M m f env os s e ∧ e.Cut M W j m os e')
    {f : Func d} {env : Env d} {o : Operation d} {os : List (Operation d)}
    {s : TraceState Mem unit} {args : HVector toType (sig o.op)} {sym : Name} {ts : List d.Ty}
    {cargs : HVector toType ts} {n' : Nat} {t₀ : List (Step A)} {s₁ : TraceState Mem unit}
    {g : Func d} {body : List (Operation d)} {genv : Env d} {e₁' : End}
    (hreg : o.ownsCoreRegion = false) (hargs : env.operands (sig o.op) o.operands = .ok args)
    (hT : isTerminator o.op = true) (hos : os = [])
    (ht : Func.TTailsAt M f o args s (n + j) sym ts cargs n' t₀ s₁) (hg : M.func? sym = some g)
    (hgr : g.results = f.results) (hen : g.enter cargs.toDVals = .ok (body, genv))
    (hx : Func.traceTail (Step A) M n' g cargs.toDVals body s₁ e₁')
    (hne : TraceEnd.NotStuck (e₁'.after t₀))
    (hP : TraceEnd.RetPaced M W (n + j + 1) (o :: os) (e₁'.after t₀)) :
    ∃ e, Func.traceOps (Step A) M (n + 1) f env (o :: os) s e ∧
      e.Cut M W j (n + 1) (o :: os) (e₁'.after t₀) := by
  have hpace := Func.traceOps_retPaced A hooks hone hW
  have mk : ∀ {x}, TraceEnd.NotStuck x → Func.TStepPath M n f env o os s x →
      Func.traceOps (Step A) M (n + 1) f env (o :: os) s x :=
    fun hx h => (Func.tStepPath_iff hx).2 h
  have hne₂ : TraceEnd.NotStuck e₁' := by
    rintro st t s₂ rfl
    exact hne st (t₀ ++ t) _ rfl
  rcases ht.down (k := n) (j := j) with ⟨m, rfl, ht'⟩ | ⟨hn, hpc, hs⟩
  case inr =>
    subst hn
    rw [Nat.zero_add] at hP
    have ht₀ := hone.2.2 _ _ _ _ _ hs
    refine ⟨_, mk (TraceEnd.notStuck_ok _ _ _) (.tailPickExh hreg hargs hT hos hpc hs rfl),
      TraceEnd.Cut.pickExh hpos (Module.callHead?_picked os hpc) ht₀
        (TraceEnd.NotStuck.of_after hne) hP ?_⟩
    rintro vs k t s' rfl
    rcases Func.traceTail_ticks hooks hx with ⟨r, t', h, -⟩ | ⟨args', t₁, s₂, e₂, hr, ht₁, he⟩
    · cases h
    rcases e₂ with _ | ⟨y, t₂, s₃⟩
    · cases he
    simp only [TraceEnd.after, Except.ok.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    have := (hpace _ _ _ _ _ _ hr (TraceEnd.notStuck_ok _ _ _)).2.1
    rw [Step.ticks_append, ht₁]
    omega
  have hm := ht'.le
  obtain ⟨e₂, hx', hcut⟩ := Func.traceTail_cut A hooks
    (fun env s e' h hn => ih m (by omega) j _ env _ s e' h hn) hx hne₂
  cases ht' with
  | fixed hc =>
    have hcut' := hcut.tail (Module.callHead?_call os hc hg hen)
    refine ⟨_, mk hcut'.notStuck.after (.tail hreg hargs hT hos (.fixed hc) hg hgr hen hx'), ?_⟩
    simp only [TraceEnd.after_nil]
    exact hcut'
  | picked hpc hs =>
    have hcut' := hcut.tailPicked hW (Module.callHead?_picked os hpc) (hone.2.2 _ _ _ _ _ hs)
    exact ⟨_, mk hcut'.notStuck (.tail hreg hargs hT hos (.picked hpc hs) hg hgr hen hx'), hcut'⟩

end Koan
