import Koan.Execution.TraceMoves
import Koan.Execution.TraceExitAllowed
import Koan.Execution.TraceEnters

/-!
# Guards: the source path that a proof of refinement picks

A proof that a target's traced run refines a source's follows the target op
by op. At each op the source's monotone rule gives an outcome that allows
the target's: an existential, so the source's path is the one the proof
picks. An external call of the core is monotone only where the two calls
let escape the same allocations, in the same order (the human's rulings of
2026-11-21 and 2026-11-22 on #51, Q4 to Q6), and whether they do depends
on that path. So the condition under which refinement holds binds the
source's path, through a _guard_ (`TCfg.Guard`): a set of pairs of
configurations, the source's and the target's, with five requirements.

* _Operation inputs._ At a nonterminator running its own rule, the
  operands and states in the selected pair meet that operation's agreement.
  A volatile store can require its stored values to grant the same handles
  without giving the world a handle to its destination.

* _Next steps._ When the target goes on by a step of its frame, an op by
  its own rule, a jump, an external call or a call whose callee returns
  (`TCfg.Next`), and the source has such a step that ends matched with the
  target's (`TCfg.Matched`), with acts that the target's refine, the
  source has one that ends in a pair of the set.
* _Calls that enter a function._ When the target enters a callee that
  both modules run, and the source has a call to it on arguments that the
  target's refine, each entry of the source's into the callee, after what
  the call does at the places of the callee's signature (#53), is paired
  in the set with each of the target's that it refines. If the symbol names different
  functions, the selected arguments and states meet the old function's
  black-box entry condition.
* _Tail calls that enter a function._ The same, for a tail call
  (ADR-2026-11-09-1553): the callees' entries are paired with the caller's
  frame left and a fresh one entered, and a black box's entry condition
  holds of the states with the caller's frame left, as a call from there
  would start.
* _External calls._ When the target calls an external declaration, and the
  source has a call to it on arguments that the target's refine, the
  source has one where the two calls agree. That call shows, by the
  external-call rule's guarded obligation, that the source has a step
  matching the target's; the step the proof then takes is the guard's.

Each clause only says which of the source's steps to take; none says that
one exists, so a guard restates no conclusion of the proofs that use it.
Where the two calls always agree, as in a dialect whose external calls show
no event, the set of all pairs is a guard (`TCfg.Guard.always`); in one
module whose calls enter their callees in one way, so are the pairs of equal
configurations (`TCfg.Guard.eq`, `Koan.Execution.TraceGuardInstances`).

A step of a frame that the source takes goes on as the source's run of the
ops after it, so a path of the step's next configuration that the target's
path allows gives one of the configuration (`TCfg.Next.tAllowed`,
`Koan.Execution.TraceGuardCall`).
-/

namespace Koan

open Memory

variable {A : Type} {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem]
  {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d (TraceM (Step A) (TraceState Mem unit))]
  [DialectExtCall d (TraceM (Step A) (TraceState Mem unit))] {M : Module d}

variable (A) in
/-- A step of a configuration that stays in its frame, after the marked trace
`t` and with `F` steps of fuel: an op that runs by its own rule, with one of
its outcomes; a call of an external declaration, with one of the
external-call rule's outcomes; a terminator that jumps; or a call whose
callee returns at the budget `U`. They are the moves (`TCfg.Move`) other
than entering a callee. -/
inductive TCfg.Next (M : Module d) : TCfg d Mem unit → TCfg d Mem unit → List (Step A) → Nat → Prop
  | denote {f : Func d} {env : Env d} {o : Operation d} {os : List (Operation d)}
      {s s₁ : TraceState Mem unit} {args : HVector toType (sig o.op)}
      {rs : HVector toType (returnTypes o.op)} {t : List (Step A)} :
      o.ownsCoreRegion = false → env.operands (sig o.op) o.operands = .ok args →
      isTerminator o.op = false → callee? o.op = none →
      DialectDenote.denote (m := TraceM (Step A) (TraceState Mem unit)) o.op args s (.ok (rs, t, s₁)) →
      (o.results.map (·.1)).length = rs.toDVals.length →
      TCfg.Next M ⟨f, env, o :: os, s⟩ ⟨f, (o.results.map (·.1)).zip rs.toDVals ++ env, os, s₁⟩ t 1
  | ext {f : Func d} {env : Env d} {o : Operation d} {os : List (Operation d)}
      {s s₁ s₂ : TraceState Mem unit} {args : HVector toType (sig o.op)} {δ : Nat} {sym : Name}
      {ts : List d.Ty} {cargs : HVector toType ts} {t₀ : List (Step A)} {vs : List (DVal d)}
      {t : List (Step A)} :
      o.ownsCoreRegion = false → env.operands (sig o.op) o.operands = .ok args →
      isTerminator o.op = false → Func.TCallsAt M o args s δ sym ts cargs 0 t₀ s₁ →
      M.func? sym = none → M.declares sym ts (returnTypes o.op) = true →
      DialectExtCall.extCall (m := TraceM (Step A) (TraceState Mem unit)) sym cargs.toDVals
        (returnTypes o.op) s₁ (.ok (vs, t, s₂)) →
      vs.map (·.1) = returnTypes o.op → (o.results.map (·.1)).length = vs.length →
      TCfg.Next M ⟨f, env, o :: os, s⟩ ⟨f, (o.results.map (·.1)).zip vs ++ env, os, s₂⟩ (t₀ ++ t)
        (δ + 1)
  | goto {f : Func d} {env env₁ : Env d} {o : Operation d} {os : List (Operation d)}
      {s s₁ : TraceState Mem unit} {args : HVector toType (sig o.op)} {i : Nat} {t : List (Step A)}
      {b : Block d} :
      o.ownsCoreRegion = false → env.operands (sig o.op) o.operands = .ok args →
      isTerminator o.op = true → os = [] →
      DialectDenote.exit (m := TraceM (Step A) (TraceState Mem unit)) o.op args s (.ok (.goto i, t, s₁)) →
      f.jump env o.succs i = .ok (b, env₁) → callee? o.op = none →
      TCfg.Next M ⟨f, env, o :: os, s⟩ ⟨f, env₁, b.body, s₁⟩ t 1
  | ret {f : Func d} {env : Env d} {o : Operation d} {os : List (Operation d)}
      {s s₁ s₂ : TraceState Mem unit} {args : HVector toType (sig o.op)} {δ : Nat} {sym : Name}
      {ts : List d.Ty} {cargs : HVector toType ts} {t₀ : List (Step A)} {g : Func d}
      {body : List (Operation d)} {genv : Env d} {U k : Nat} {vs : List (DVal d)}
      {t : List (Step A)} :
      o.ownsCoreRegion = false → env.operands (sig o.op) o.operands = .ok args →
      isTerminator o.op = false → Func.TCallsAt M o args s δ sym ts cargs 0 t₀ s₁ →
      M.func? sym = some g → g.enter cargs.toDVals = .ok (body, genv) →
      Func.traceCall (Step A) M U g cargs.toDVals body s₁ (.ok (.ok (.ret (vs, k)), t, s₂)) →
      vs.map (·.1) = returnTypes o.op → (o.results.map (·.1)).length = vs.length →
      TCfg.Next M ⟨f, env, o :: os, s⟩ ⟨f, (o.results.map (·.1)).zip vs ++ env, os, s₂⟩ (t₀ ++ t)
        (U + δ + 1)

/-- A step of a frame is a move. -/
theorem TCfg.Next.move {c c₁ : TCfg d Mem unit} {t : List (Step A)} {F : Nat}
    (h : TCfg.Next A M c c₁ t F) : TCfg.Move A M c c₁ t F := by
  cases h with
  | denote hreg hargs hT hc hx hlen => exact .denote hreg hargs hT hc hx hlen
  | ext hreg hargs hT hc hg hd hx hty hlen => exact .ext hreg hargs hT hc hg hd hx hty hlen
  | goto hreg hargs hT hos hx hj hc => exact .goto hreg hargs hT hos hx hj hc
  | ret hreg hargs hT hc hg hen hx hty hlen => exact .ret hreg hargs hT hc hg hen hx hty hlen

section

variable [HRefinement A A] [TyRefinement d.Ty]

/-- The source's configuration `c` is matched with the target's `c'`: the same
ops of the same function, from an environment and a traced state that the
target's refine. -/
structure TCfg.Matched (c c' : TCfg d Mem unit) : Prop where
  f : c.f = c'.f
  os : c.os = c'.os
  env : c.env.IsRefinedBy c'.env
  s : c.s ⊑ c'.s

variable (A) in
/-- A guard of the source module `M` and the target module `M'`, under the
agreement `agree` of two external calls: a set `G` of pairs of
configurations, the source's first, closed in four ways. Where the target
goes on by a step of its frame, and the source has a step that ends matched
with it, with acts that the target's refine, the source has one that ends
in a pair of `G`. Where the target enters a callee that both modules run,
and the source calls it on arguments that the target's refine, the source
has such a call each of whose entries into the callee, `Func.TEnters`, is
paired in `G` with each of the target's that it refines. Where the symbol names different functions, the selected call
meets the old function's entry condition `atCall`. A tail call is closed in
the same way, its entries with the caller's frame left and a fresh one
entered, and `atCall` at the states with the caller's frame left. Where the target calls an external declaration, and the source calls
it on arguments that the target's refine, the source has such a call where
the two agree. A nonterminator that runs its own rule compares its
operands and traced states by the operation-specific agreement. -/
structure TCfg.Guard
    (agree : TraceAgree d (TraceState Mem unit))
    (M M' : Module d) (G : TCfg d Mem unit → TCfg d Mem unit → Prop)
    (atCall : Func d → CallInputRel d (TraceState Mem unit) :=
      fun _ => ExtAgree.always) : Prop where
  operation : ∀ {c c' : TCfg d Mem unit} {o : Operation d} {os : List (Operation d)}
    {args args' : HVector toType (sig o.op)}, G c c' → c.os = o :: os → c'.os = o :: os →
    c.env.operands (sig o.op) o.operands = .ok args → c'.env.operands (sig o.op) o.operands = .ok args' →
    o.ownsCoreRegion = false → isTerminator o.op = false → callee? o.op = none →
    agree.operation o.op args.toDVals c.s args'.toDVals c'.s
  next : ∀ {c c' c₁' : TCfg d Mem unit} {t' : List (Step A)} {F' : Nat}, G c c' →
    TCfg.Next A M' c' c₁' t' F' →
    (∃ c₁ t F, TCfg.Next A M c c₁ t F ∧ c₁.Matched c₁' ∧ Step.actsOf t ⊑ Step.actsOf t') →
    ∃ c₁ t F, TCfg.Next A M c c₁ t F ∧ c₁.Matched c₁' ∧ Step.actsOf t ⊑ Step.actsOf t' ∧ G c₁ c₁'
  enter : ∀ {c c' : TCfg d Mem unit} {o : Operation d} {os : List (Operation d)}
    {args args' : HVector toType (sig o.op)} {n n' : Nat} {sym : Name} {ts : List d.Ty}
    {cargs' : HVector toType ts} {t₀' : List (Step A)} {s₁' : TraceState Mem unit} {g g' : Func d}
    {body : List (Operation d)} {genv' : Env d}, G c c' → c.os = o :: os → c'.os = o :: os →
    c.env.operands (sig o.op) o.operands = .ok args →
    c'.env.operands (sig o.op) o.operands = .ok args' → o.ownsCoreRegion = false → isTerminator o.op = false →
    Func.TCallsAt M' o args' c'.s n sym ts cargs' n' t₀' s₁' → M.func? sym = some g →
    M'.func? sym = some g' → g'.enter cargs'.toDVals = .ok (body, genv') →
    (∃ (cargs : HVector toType ts) (t₀ : List (Step A)) (s₁ : TraceState Mem unit),
      Func.TCallsAt M o args c.s n sym ts cargs n' t₀ s₁ ∧
      cargs.Forall₂ TyRefinement.IsRefinedBy cargs' ∧ t₀ ⊑ t₀' ∧ s₁ ⊑ s₁') →
    ∃ (cargs : HVector toType ts) (t₀ : List (Step A)) (s₁ : TraceState Mem unit),
      Func.TCallsAt M o args c.s n sym ts cargs n' t₀ s₁ ∧
      cargs.Forall₂ TyRefinement.IsRefinedBy cargs' ∧ t₀ ⊑ t₀' ∧ s₁ ⊑ s₁' ∧
      (g = g' → ∀ t s₂ env t' s₂' env', Func.TEnters (Step A) g' cargs.toDVals s₁ t s₂ env →
        Func.TEnters (Step A) g' cargs'.toDVals s₁' t' s₂' env' → env.IsRefinedBy env' → s₂ ⊑ s₂' →
        G ⟨g', env, body, s₂⟩ ⟨g', env', body, s₂'⟩) ∧
      (g ≠ g' → atCall g cargs.toDVals s₁ cargs'.toDVals s₁')
  tail : ∀ {c c' : TCfg d Mem unit} {o : Operation d} {os : List (Operation d)}
    {args args' : HVector toType (sig o.op)} {n n' : Nat} {sym : Name} {ts : List d.Ty}
    {cargs' : HVector toType ts} {t₀' : List (Step A)} {s₁' : TraceState Mem unit} {g g' : Func d}
    {body : List (Operation d)} {genv' : Env d}, G c c' → c.os = o :: os → c'.os = o :: os →
    c.env.operands (sig o.op) o.operands = .ok args →
    c'.env.operands (sig o.op) o.operands = .ok args' → o.ownsCoreRegion = false → isTerminator o.op = true →
    Func.TTailsAt M' c'.f o args' c'.s n sym ts cargs' n' t₀' s₁' → M.func? sym = some g →
    M'.func? sym = some g' → g'.enter cargs'.toDVals = .ok (body, genv') →
    (∃ (cargs : HVector toType ts) (t₀ : List (Step A)) (s₁ : TraceState Mem unit),
      Func.TTailsAt M c.f o args c.s n sym ts cargs n' t₀ s₁ ∧
      cargs.Forall₂ TyRefinement.IsRefinedBy cargs' ∧ t₀ ⊑ t₀' ∧ s₁ ⊑ s₁') →
    ∃ (cargs : HVector toType ts) (t₀ : List (Step A)) (s₁ : TraceState Mem unit),
      Func.TTailsAt M c.f o args c.s n sym ts cargs n' t₀ s₁ ∧
      cargs.Forall₂ TyRefinement.IsRefinedBy cargs' ∧ t₀ ⊑ t₀' ∧ s₁ ⊑ s₁' ∧
      (g = g' → ∀ t s₂ env t' s₂' env', Func.TTailEnters (Step A) g' cargs.toDVals s₁ t s₂ env →
        Func.TTailEnters (Step A) g' cargs'.toDVals s₁' t' s₂' env' → env.IsRefinedBy env' →
        s₂ ⊑ s₂' → G ⟨g', env, body, s₂⟩ ⟨g', env', body, s₂'⟩) ∧
      (g ≠ g' → atCall g cargs.toDVals { s₁ with mem := s₁.mem.exit } cargs'.toDVals
        { s₁' with mem := s₁'.mem.exit })
  ext : ∀ {c c' : TCfg d Mem unit} {o : Operation d} {os : List (Operation d)}
    {args args' : HVector toType (sig o.op)} {n n' : Nat} {sym : Name} {ts : List d.Ty}
    {cargs' : HVector toType ts} {t₀' : List (Step A)} {s₁' : TraceState Mem unit}, G c c' →
    c.os = o :: os → c'.os = o :: os → c.env.operands (sig o.op) o.operands = .ok args →
    c'.env.operands (sig o.op) o.operands = .ok args' → o.ownsCoreRegion = false → isTerminator o.op = false →
    Func.TCallsAt M' o args' c'.s n sym ts cargs' n' t₀' s₁' → M'.func? sym = none →
    M'.declares sym ts (returnTypes o.op) = true →
    (∃ (cargs : HVector toType ts) (t₀ : List (Step A)) (s₁ : TraceState Mem unit),
      Func.TCallsAt M o args c.s n sym ts cargs n' t₀ s₁ ∧
      cargs.Forall₂ TyRefinement.IsRefinedBy cargs' ∧ t₀ ⊑ t₀' ∧ s₁ ⊑ s₁') →
    ∃ (cargs : HVector toType ts) (t₀ : List (Step A)) (s₁ : TraceState Mem unit),
      Func.TCallsAt M o args c.s n sym ts cargs n' t₀ s₁ ∧
      cargs.Forall₂ TyRefinement.IsRefinedBy cargs' ∧ t₀ ⊑ t₀' ∧ s₁ ⊑ s₁' ∧
      agree.external cargs.toDVals s₁ cargs'.toDVals s₁'

end

end Koan
