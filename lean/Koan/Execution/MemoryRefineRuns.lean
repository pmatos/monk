import Koan.Execution.MemoryRefineBelow

/-!
# A call with memory on arguments and memories that refine others

The first of the two refinement theorems for whole functions with memory:
on arguments that refine others, and from memories that refine others, a
function's observable behaviour from given memories, the memories it ends
with included, refines its behaviour on those others. It holds for every
function of every module, calls and recursion included, when the
ops with no callee of the function and of the module's
functions are monotone with memory. A function's runs with memory start
from the memories its run's items give, which refine themselves, so on arguments that
refine others, its runs with memory refine its runs with memory on those
others.

Both function-level theorems with memory are instances of one, as for runs
in the set monad (the section on a call on arguments that refine others):
a function of a source module, and the same function of a target module
whose calls name the same functions as the source's, or black boxes with
memory. Each outcome of the target is allowed by one of the source:

* a return or UB at some budget, by the section on every return and UB of
  the target with memory;
* divergence: if the source hits UB at some budget, it allows anything; if
  not, then for each budget of the source, the target runs out of fuel at a
  large enough budget, on a path that the source allows at its budget, by
  the section on divergence of the target with memory, so the source runs
  out of fuel there. That section asks that the runs of each black box's
  target be bounded by one budget; the section on divergence with ops of
  finitely many outcomes asks for none.

The run of a function runs its entry block's ops in a frame, as a call does,
so each outcome of its run is one of the run of those ops, allowed as a
callee's is.
-/

namespace Koan

open SetM Memory

variable {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem]
  {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d (StateT (Memories Mem unit) SetM)] [TyRefinement d.Ty]

/-- Each return and each UB of a function's behaviour from given memories in
the target module, on arguments that refine others and from memories that
refine others, is allowed by its behaviour from those others in the source
module, when every call names the same function in both modules or a black
box with memory, and every op with no callee of the
function and of the source module's functions is monotone with memory. No
black box needs a budget. -/
theorem Func.memRunsFrom_retUB_allowed {M M' : Module d}
    (hmono : ∀ g ∈ M.funcs, g.MemOpsMonotone Mem unit) (hh : HooksStateMonotone (Memories Mem unit) d)
    (hcalls : MemCallsRefined Mem unit M M')
    (f : Func d) (hf : f.MemOpsMonotone Mem unit)
    (hd : (M.HooksDefaultOn₂ (StateT (Memories Mem unit) SetM) M' ∧ f.HooksDefaultAt (StateT (Memories Mem unit) SetM)) ∨
      ∀ s, M.func? s = M'.func? s)
    {a a' : HVector toType (f.params.map (·.2))} (ha : a.Forall₂ TyRefinement.IsRefinedBy a')
    {S S' : Memories Mem unit} (hS : S ⊑ S') :
    ∀ t, t ≠ .fuelExhausted → observable (f.memRunsFrom M' (a', S')) t →
      ∃ s, observable (f.memRunsFrom M (a, S)) s ∧ s ⊑ t := by
  have start : ∀ {p' : List (Operation d) × Env d}, f.enter a'.toDVals = .ok p' →
      ∃ genv, f.enter a.toDVals = .ok (p'.1, genv) ∧ genv.IsRefinedBy p'.2 :=
    fun hen' => Func.enter_isRefinedBy (HVector.toDVals_isRefinedBy ha) hen'
  have back : ∀ {p : List (Operation d) × Env d} {N : Nat}
      {e : Ev (Except Stuck (Result ((List (DVal d) × Memories Mem unit) × Nat)))},
      Ev.NotStuck e.dropLeft → f.enter a.toDVals = .ok p →
      (Func.memCall M N f a.toDVals p.1 S).run e → (f.memRunsFrom M (a, S) N) e.dropLeft :=
    fun hne hen h => (Func.memRunsFrom_run hne).2 ⟨_, hen, _, h, rfl⟩
  have up : ∀ {p' : List (Operation d) × Env d}, f.enter a'.toDVals = .ok p' →
      ∀ n e', (Func.memCall M' n f a'.toDVals p'.1 S').run e' →
        MemAllowed (fun N => Func.memCall M N f a.toDVals p'.1 S) e' :=
    fun hen' n _ he' => by
      obtain ⟨F, hF, hFf⟩ := MemTailCase.of_or_at hd
      obtain ⟨genv, hen, hgenv⟩ := start hen'
      exact Func.memCall_allowedOut hFf hh (HVector.toDVals_isRefinedBy ha) hen hen' hgenv hS
        (fun _ _ henv _ _ hT e₀ he₀ =>
          Func.memOps_allowed hmono hh hF hcalls n f _ _ _ _ _ hf (hf.enter hen') henv hT e₀ he₀) he'
  intro t hnx ht
  match t, ht with
  | .ret (vs', T'), ⟨n, hn⟩ =>
    obtain ⟨p', hen', e', he', hx⟩ :=
      (Func.memRunsFrom_run (x := .ok (.ok (.ret (vs', T')))) (fun _ h => nomatch h)).1 hn
    match e', he', hx with
    | .ok (.ok (.ret (_, k'))), he', rfl =>
      obtain ⟨genv, hen, -⟩ := start hen'
      rcases up hen' n _ he' with ⟨N, r, h⟩ | ⟨N, ⟨vs, T⟩, k, h, hle⟩
      · exact ⟨.ub r, ⟨N, back (e := .ub r) (fun _ h => nomatch h) hen h⟩, trivial⟩
      · exact ⟨.ret (vs, T), ⟨N, back (e := .ok (.ok (.ret ((vs, T), k)))) (fun _ h => nomatch h)
          hen h⟩, hle⟩
  | .ub r', ⟨n, hn⟩ =>
    obtain ⟨p', hen', e', he', hx⟩ :=
      (Func.memRunsFrom_run (x := .ub r') (fun _ h => nomatch h)).1 hn
    match e', he', hx with
    | .ub _, he', rfl =>
      obtain ⟨genv, hen, -⟩ := start hen'
      obtain ⟨N, r, h⟩ := up hen' n _ he'
      exact ⟨.ub r, ⟨N, back (e := .ub r) (fun _ h => nomatch h) hen h⟩, trivial⟩
  | .fuelExhausted, _ => exact absurd rfl hnx

/-- A function's behaviour from given memories in the target module, on
arguments that refine others and from memories that refine others, refines
its behaviour from those others in the source module, the memories they end
with included, when every call names the same function in both modules or a
black box with memory, and every op with no callee of
the function and of the source module's functions is monotone with
memory, and the runs of each black box's target are bounded by one
budget. -/
theorem Func.memRunsFrom_isRefinedBy_of_calls {M M' : Module d}
    (hmono : ∀ g ∈ M.funcs, g.MemOpsMonotone Mem unit) (hh : HooksStateMonotone (Memories Mem unit) d)
    {bound : Nat}
    (hcalls : MemCallsRefined Mem unit M M') (hbnd : MemCallsBounded Mem unit M M' bound)
    (f : Func d) (hf : f.MemOpsMonotone Mem unit)
    (hd : (M.HooksDefaultOn₂ (StateT (Memories Mem unit) SetM) M' ∧ f.HooksDefaultAt (StateT (Memories Mem unit) SetM)) ∨
      ∀ s, M.func? s = M'.func? s)
    {a a' : HVector toType (f.params.map (·.2))} (ha : a.Forall₂ TyRefinement.IsRefinedBy a')
    {S S' : Memories Mem unit} (hS : S ⊑ S') :
    observable (f.memRunsFrom M (a, S)) ⊑ observable (f.memRunsFrom M' (a', S')) := by
  have start : ∀ {p' : List (Operation d) × Env d}, f.enter a'.toDVals = .ok p' →
      ∃ genv, f.enter a.toDVals = .ok (p'.1, genv) ∧ genv.IsRefinedBy p'.2 :=
    fun hen' => Func.enter_isRefinedBy (HVector.toDVals_isRefinedBy ha) hen'
  have back : ∀ {p : List (Operation d) × Env d} {N : Nat}
      {e : Ev (Except Stuck (Result ((List (DVal d) × Memories Mem unit) × Nat)))},
      Ev.NotStuck e.dropLeft → f.enter a.toDVals = .ok p →
      (Func.memCall M N f a.toDVals p.1 S).run e → (f.memRunsFrom M (a, S) N) e.dropLeft :=
    fun hne hen h => (Func.memRunsFrom_run hne).2 ⟨_, hen, _, h, rfl⟩
  intro t ht
  match t, ht with
  | .ret _, ht | .ub _, ht =>
    exact Func.memRunsFrom_retUB_allowed hmono hh hcalls f hf hd ha hS _ (fun h => nomatch h) ht
  | .fuelExhausted, ht =>
    by_cases hU : ∃ N r, (f.memRunsFrom M (a, S) N).outcomes (.ub r)
    · obtain ⟨N, r, h⟩ := hU
      exact ⟨.ub r, ⟨N, h⟩, trivial⟩
    refine ⟨.fuelExhausted, fun N => ?_, trivial⟩
    obtain ⟨p', hen', e', he', hx⟩ := (Func.memRunsFrom_run (x := .ok (.ok .fuelExhausted))
      (fun _ h => nomatch h)).1 (ht ((bound + 1) * (N + 1)))
    match e', he', hx with
    | .ok (.ok .fuelExhausted), he', _ =>
      obtain ⟨genv, hen, hgenv⟩ := start hen'
      obtain ⟨F, hF, hFf⟩ := MemTailCase.of_or_at hd
      have hm := Func.memCall_allowedBelowOut hFf hh (HVector.toDVals_isRefinedBy ha) hen hen' hgenv hS
        (fun _ _ henv _ _ hT e₀ he₀ => Func.memOps_allowedBelow hmono hh hF hcalls hbnd _
          f _ _ _ _ _ N hf (hf.enter hen') henv hT (Nat.le_refl _) e₀ he₀) he'
      rcases hm with h | ⟨N', r, h⟩
      · exact back (e := .ok (.ok .fuelExhausted)) (fun _ h => nomatch h) hen h
      · exact absurd ⟨N', r, back (e := .ub r) (fun _ h => nomatch h) hen h⟩ hU

/-- Refined arguments and memories: a function's behaviour from memories
that refine others, on arguments that refine others, a poison by any value,
refines its behaviour from those others, the memories they end with
included, in every module, calls and recursion included, when every op with no
callee of the function and of the module's
functions is monotone with memory. -/
theorem Func.memRunsFrom_args_isRefinedBy (M : Module d)
    (hmono : ∀ g ∈ M.funcs, g.MemOpsMonotone Mem unit) (hh : HooksStateMonotone (Memories Mem unit) d)
    (f : Func d) (hf : f.MemOpsMonotone Mem unit)
    {a a' : HVector toType (f.params.map (·.2))} (ha : a.Forall₂ TyRefinement.IsRefinedBy a')
    {S S' : Memories Mem unit} (hS : S ⊑ S') :
    observable (f.memRunsFrom M (a, S)) ⊑ observable (f.memRunsFrom M (a', S')) :=
  Func.memRunsFrom_isRefinedBy_of_calls hmono hh (bound := 0)
    ⟨fun _ => .inl rfl, fun _ _ _ h => h, fun _ _ _ h => h⟩
    (fun _ _ _ h => absurd rfl h) f hf (.inr fun _ => rfl) ha hS


end Koan
