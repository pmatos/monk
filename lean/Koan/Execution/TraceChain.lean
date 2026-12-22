import Koan.Execution.TraceStepPaths
import Koan.Execution.TraceCallPath
import Koan.Execution.TraceHooksSilent
import Koan.Execution.TraceSteps

/-!
# Calls between two steps

In the traced layer of marked traces, each op that runs by its own rule shows
a step, and a call shows none: the ops of its callee show theirs
(`Koan.Execution.TraceDialect`). Each op, a call included, takes one step of
fuel; an op whose callee is picked takes one more, after its rule's step. So the fuel that a run spends between two of its steps is the fuel of
the calls it makes before its next step. Divergence needs a bound on it, the
same for every path of every run of the module, so that a run cut at a
budget has taken a known number of steps.

The calls before a step form a _chain_. When the first op of the ops a run
goes on with calls a function of the module, the run enters that function's
entry block, whose first op may call another function, and so on, until an
op that runs by its own rule, or a call of an external declaration, which
runs by the external-call rule and shows a step too. The chain depends only
on the module, not on
values: an op's callee is its symbol's function, and the callee starts at
its entry block. A tail call (ADR-2026-11-09-1553) of a callee that its op
names is a call of the chain too: it shows no step, and its callee starts
at its entry block in its place. An op whose rule picks its callee when it runs (#48) ends
the chain: its rule shows a step before the call. So each list of ops
starts a chain of a fixed length, or an endless one.

* _The bound._ A chain starting at a call goes on from the entry block of a
  function of the module, and there are finitely many of those. So the
  chains of the module have a largest length, and every list of ops starts
  a chain of at most one more call, or an endless one.
* _A cycle never shows a step again._ A list of ops that starts an endless
  chain calls, then calls again in the callee, forever: a path from it never
  returns, never hits UB, and shows nothing. It runs out of fuel or is
  stuck.
-/

namespace Koan

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]

/-! # Chains of calls -/

/-- The ops of the entry block of the function that the first of the ops
`os` calls, in its place or not, when it is an op that names a function of
the module `M` that has an entry block as its callee. -/
def Module.callHead? (M : Module d) : List (Operation d) → Option (List (Operation d))
  | [] => none
  | o :: _ =>
    match callee? o.op with
      | some (.fixed s) => match M.func? s with
        | none => none
        | some g => g.blocks.head?.map (·.body)
      | _ => none

/-- The ops `os` start a chain of `c` calls in the module `M`: `c` calls, each
the first op of its callee's entry block but the first, before an op that is
not a call of a function of the module with an entry block. -/
inductive Module.CallChain (M : Module d) : List (Operation d) → Nat → Prop
  | stop {os : List (Operation d)} : M.callHead? os = none → M.CallChain os 0
  | call {os body : List (Operation d)} {c : Nat} :
      M.callHead? os = some body → M.CallChain body c → M.CallChain os (c + 1)

variable {M : Module d}

omit [TyDenote d.Ty] [DecidableEq d.Ty] in
omit [DialectSignature d] in
/-- A list of ops starts at most one chain. -/
theorem Module.CallChain.unique {os : List (Operation d)} {c c' : Nat} (h : M.CallChain os c)
    (h' : M.CallChain os c') : c = c' := by
  induction h generalizing c' with
  | stop hn =>
    cases h' with
    | stop _ => rfl
    | call hs _ => rw [hn] at hs; cases hs
  | call hs _ ih =>
    cases h' with
    | stop hn => rw [hn] at hs; cases hs
    | call hs' h' =>
      rw [hs] at hs'
      cases hs'
      rw [ih h']

omit [TyDenote d.Ty] [DecidableEq d.Ty] in
omit [DialectSignature d] in
/-- An op with no callee starts no call. -/
theorem Module.callHead?_noCallee {o : Operation d} (os : List (Operation d))
    (hc : callee? o.op = none) : M.callHead? (o :: os) = none := by
  simp [Module.callHead?, hc]

omit [TyDenote d.Ty] [DecidableEq d.Ty] in
omit [DialectSignature d] in
/-- An op whose callee is picked starts no call: its rule shows a step
first. -/
theorem Module.callHead?_picked {o : Operation d} (os : List (Operation d))
    (hc : callee? o.op = some .picked) : M.callHead? (o :: os) = none := by
  simp [Module.callHead?, hc]

omit [TyDenote d.Ty] in
omit [DecidableEq d.Ty] in
omit [DialectSignature d] in
/-- A call of a symbol that names no function of the module, as a call of
an external declaration, starts no call. -/
theorem Module.callHead?_noFunc {o : Operation d} (os : List (Operation d)) {sym : Name}
    (hc : callee? o.op = some (.fixed sym)) (hg : M.func? sym = none) :
    M.callHead? (o :: os) = none := by
  simp [Module.callHead?, hc, hg]

omit [DialectSignature d] in
/-- A call of a function of the module that enters it, in its place or not,
starts a call of the ops of its entry block. -/
theorem Module.callHead?_call {o : Operation d} (os : List (Operation d)) {sym : Name} {g : Func d}
    {dvs : List (DVal d)} {body : List (Operation d)} {genv : Env d}
    (hc : callee? o.op = some (.fixed sym))
    (hg : M.func? sym = some g) (hen : g.enter dvs = .ok (body, genv)) :
    M.callHead? (o :: os) = some body := by
  obtain ⟨e, he, -, -, hp⟩ := Func.enter_eq_ok hen
  cases hp
  simp [Module.callHead?, hc, hg, he]

omit [TyDenote d.Ty] [DecidableEq d.Ty] in
omit [DialectSignature d] in
/-- The chains of a module have a bound: some `W` exceeds the length of every
chain by at least two, one for the op that ends the chain and one for a
picked call that may start it (#48). -/
theorem Module.exists_callBound (M : Module d) :
    ∃ W, 0 < W ∧ ∀ os c, M.CallChain os c → c + 2 ≤ W := by
  have hg : ∀ g ∈ M.funcs, ∃ m, ∀ body c, g.blocks.head?.map (·.body) = some body →
      M.CallChain body c → c ≤ m := fun g _ => by
    by_cases h : ∃ body c, g.blocks.head?.map (·.body) = some body ∧ M.CallChain body c
    · obtain ⟨body, c, hb, hc⟩ := h
      refine ⟨c, fun body' c' hb' hc' => ?_⟩
      rw [hb] at hb'
      cases hb'
      exact Nat.le_of_eq (hc'.unique hc)
    · exact ⟨0, fun body c hb hc => absurd ⟨body, c, hb, hc⟩ h⟩
  obtain ⟨m, hm⟩ := List.exists_budget
    (Q := fun (g : Func d) m => ∀ body c, g.blocks.head?.map (·.body) = some body → M.CallChain body c → c ≤ m)
    (fun _ _ _ hle hq body c hb hc => Nat.le_trans (hq body c hb hc) hle) hg
  refine ⟨m + 3, by omega, fun os c h => ?_⟩
  cases h with
  | stop _ => omega
  | @call _ body c hs hc =>
    match os, hs with
    | o :: _, hs =>
      simp only [Module.callHead?] at hs
      split at hs
      · split at hs
        · cases hs
        rename_i g hfg
        have := hm g (List.mem_of_find?_eq_some hfg) body c hs hc
        omega
      · cases hs

/-! # A cycle never shows a step again -/

open Memory

variable {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem] {B : Type}
  [DialectDenote d (TraceM B (TraceState Mem unit))]
  [DialectExtCall d (TraceM B (TraceState Mem unit))]

/-- A path that is not stuck of a traced run of ops that start no chain, an
endless one, shows nothing, when the places of a call show nothing: it runs
out of fuel, or hits UB where a call's places do. -/
theorem Func.traceOps_silent (hooks : HooksSilent B (TraceState Mem unit) d)
    (n : Nat) :
    ∀ (f : Func d) (env : Env d) (os : List (Operation d)) (s : TraceState Mem unit),
      (∀ c, ¬ M.CallChain os c) →
      ∀ e, Func.traceOps B M n f env os s e → TraceEnd.NotStuck e →
        (∃ s', e = .ok (.ok .fuelExhausted, [], s')) ∨ ∃ r, e = .error (r, []) := by
  have hp := HooksSilent.places hooks
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro f env os s hno e he hne
    match n, os, he with
    | 0, _, he => exact .inl ⟨s, Func.traceOps_zero.1 he⟩
    | _ + 1, [], _ => exact absurd (Module.CallChain.stop rfl) (hno 0)
    | n + 1, o :: os, he =>
      have callee : ∀ {sym g genv body e₁},
          callee? o.op = some (.fixed sym) →
          M.func? sym = some g → ∀ {args : HVector toType (sig o.op)},
          g.enter args.toDVals = .ok (body, genv) → Func.traceCall B M n g args.toDVals body s e₁ →
          TraceEnd.NotStuck e₁ →
          (∃ s', e₁ = .ok (.ok .fuelExhausted, [], s')) ∨ ∃ r, e₁ = .error (r, []) := by
        intro sym g genv body e₁ hc hg args hen h₁ hne₁
        have hno' : ∀ c, ¬ M.CallChain body c := fun c hch =>
          hno (c + 1) (.call (Module.callHead?_call os hc hg hen) hch)
        cases Func.traceCall_iff.1 h₁ with
        | slotUB hs =>
          have := hp.1 _ _ _ _ hs
          simp only [TraceEnd.trace] at this
          exact .inr ⟨_, by rw [this]⟩
        | enterUB hs he =>
          have h₁ := hp.1 _ _ _ _ hs
          have h₂ := hp.2.1 _ _ _ _ he
          simp only [TraceEnd.trace] at h₁ h₂
          exact .inr ⟨_, by rw [h₁, h₂]; rfl⟩
        | body hs he hr hne₂ =>
          have h₁ := hp.1 _ _ _ _ hs
          have h₂ := hp.2.1 _ _ _ _ he
          simp only [TraceEnd.trace] at h₁ h₂
          subst h₁ h₂
          rename_i e₂
          have hns : TraceEnd.NotStuck e₂ := by
            rintro st t s₂ rfl
            exact hne₁ st t _ rfl
          rcases ih n (Nat.lt_succ_self n) g _ body _ hno' e₂ hr hns with ⟨s', rfl⟩ | ⟨r, rfl⟩
          · exact .inl ⟨_, rfl⟩
          · exact .inr ⟨r, rfl⟩
        | leaveUB hs he hr =>
          rcases ih n (Nat.lt_succ_self n) g _ body _ hno' _ hr (TraceEnd.notStuck_ok _ _ _) with
            ⟨s', h⟩ | ⟨r, h⟩ <;> cases h
        | ret hs he hr =>
          rcases ih n (Nat.lt_succ_self n) g _ body _ hno' _ hr (TraceEnd.notStuck_ok _ _ _) with
            ⟨s', h⟩ | ⟨r, h⟩ <;> cases h
      have stop : M.callHead? (o :: os) = none → False := fun h => hno 0 (.stop h)
      cases (Func.tStepPath_iff hne).1 he with
      | exitUB _ _ _ _ _ hc => exact (stop (Module.callHead?_noCallee os hc)).elim
      | ret _ _ _ _ _ _ hc => exact (stop (Module.callHead?_noCallee os hc)).elim
      | goto _ _ _ _ _ _ _ hc => exact (stop (Module.callHead?_noCallee os hc)).elim
      | @tail _ _ _ _ _ _ _ _ _ _ e₂ _ _ _ _ ht hg _ hen hx =>
        cases ht with
        | picked hc => exact (stop (Module.callHead?_picked os hc)).elim
        | fixed hc =>
        have hno' : ∀ c, ¬ M.CallChain _ c := fun c hch =>
          hno (c + 1) (.call (Module.callHead?_call os hc hg hen) hch)
        rcases Func.traceTail_iff.1 hx with ⟨r, t, he', rfl⟩ | ⟨args', t₁, s₁, e₃, he', hr, rfl⟩
        · have := hp.2.1 _ _ _ _ he'
          simp only [TraceEnd.trace] at this
          subst this
          exact .inr ⟨r, rfl⟩
        · have h₁ := hp.2.1 _ _ _ _ he'
          simp only [TraceEnd.trace] at h₁
          subst h₁
          have hne₃ : TraceEnd.NotStuck e₃ := by
            rintro st t s₂ rfl
            exact hne st t _ rfl
          rcases ih n (Nat.lt_succ_self n) _ _ _ _ hno' _ hr hne₃ with ⟨s', rfl⟩ | ⟨r, rfl⟩
          · exact .inl ⟨_, rfl⟩
          · exact .inr ⟨r, rfl⟩
      | tailPickUB _ _ _ _ hc => exact (stop (Module.callHead?_picked os hc)).elim
      | tailPickExh _ _ _ _ hc => exact (stop (Module.callHead?_picked os hc)).elim
      | denoteUB _ _ _ hc => exact (stop (Module.callHead?_noCallee os hc)).elim
      | denote _ _ _ hc => exact (stop (Module.callHead?_noCallee os hc)).elim
      | callUB _ _ _ hc hg hen hx =>
        cases hc with
        | picked hc => exact (stop (Module.callHead?_picked os hc)).elim
        | fixed hc =>
        rcases callee hc hg hen hx (TraceEnd.notStuck_error _ _) with ⟨_, h⟩ | ⟨r, h⟩
        · cases h
        · cases h
          exact .inr ⟨_, rfl⟩
      | callExh _ _ _ hc hg hen hx =>
        cases hc with
        | picked hc => exact (stop (Module.callHead?_picked os hc)).elim
        | fixed hc =>
        rcases callee hc hg hen hx (TraceEnd.notStuck_ok _ _ _) with ⟨_, h⟩ | ⟨_, h⟩
        · cases h
          exact .inl ⟨_, rfl⟩
        · cases h
      | callRet _ _ _ hc hg hen hx =>
        cases hc with
        | picked hc => exact (stop (Module.callHead?_picked os hc)).elim
        | fixed hc =>
        rcases callee hc hg hen hx (TraceEnd.notStuck_ok _ _ _) with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
      | extUB _ _ _ hc hg =>
        cases hc with
        | picked hc => exact (stop (Module.callHead?_picked os hc)).elim
        | fixed hc => exact (stop (Module.callHead?_noFunc os hc hg)).elim
      | ext _ _ _ hc hg =>
        cases hc with
        | picked hc => exact (stop (Module.callHead?_picked os hc)).elim
        | fixed hc => exact (stop (Module.callHead?_noFunc os hc hg)).elim
      | pickUB _ _ _ hc => exact (stop (Module.callHead?_picked os hc)).elim
      | pickExh _ _ _ hc => exact (stop (Module.callHead?_picked os hc)).elim

end Koan
