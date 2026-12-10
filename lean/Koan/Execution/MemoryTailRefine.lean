import Koan.Execution.MemoryBlackBox

/-!
# A tail call's callee, refined with memory

A tail call runs its callee in its caller's place (ADR-2026-11-09-1553):
from the memories with the caller's frame left and a fresh one entered,
and each return leaves the callee's frame and enters an empty one. That is
the run of the callee's ops from the memories with the caller's frame left
and a fresh one entered (`Func.memTail_eq`). So a tail call's callee in the
target is allowed by the source's as the callee's ops are, from the
memories with the caller's frame left, which keeps refinement, as entering
a frame does. A tail call does not run the hooks yet (#53): with the
default hooks, its callee is a call's callee from those memories
(`Func.memTail_eq_call`), which is how a tail call of a black box is
allowed. Besides:

* a tail call of the target, on operands that refine the source's, from
  memories that refine the source's, is a tail call of the source to the
  same symbol on arguments that the target's refine, from memories that the
  target's refine, or the source's rule that picks the callee hits UB;
* a black box takes the same arguments and gives the same results, with
  the same result attributes, in both modules, so the target can tail-call
  each symbol that the source can.
-/

namespace Koan

open SetM Memory

variable {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem]
  {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d (StateT (Memories Mem unit) SetM)] [TyRefinement d.Ty]

omit [TyRefinement d.Ty] in
/-- With the default hooks, a tail call's callee is its run in a call's
frame from the memories with the caller's frame left, with an empty frame
entered on each return. A tail call does not run the hooks yet (#53). -/
theorem Func.memTail_eq_call (hd : HooksDefault d (StateT (Memories Mem unit) SetM))
    (M : Module d) (n : Nat) {g : Func d} {args : List (DVal d)} {body : List (Operation d)}
    {genv : Env d} (hen : g.enter args = .ok (body, genv)) (S : Memories Mem unit) :
    Func.memTail M n g genv body S =
      Result.mapVal (fun p : List (DVal d) × Memories Mem unit => (p.1, p.2.enter)) <$>
        Func.memCall M n g args body S.exit := by
  show _ = _ <$> runFrom (Func.callBody _ g args body) S.exit
  rw [Func.memTail_eq, Func.callBody_defaults hd hen, runFrom_inFrame, Functor.map_map]
  refine congrArg (· <$> _) (funext fun r => ?_)
  cases r <;> rfl

/-- A path of a run whose returns are mapped by `F` comes from a path of
the run, which is not stuck and does not run out of fuel when the path
does not; a source that allows that path, mapped by `F`, allows the
mapped one, when `F` keeps refinement. -/
theorem MemAllowed.map_run {α β : Type} [HRefinement α α] [HRefinement β β] {F : α → β}
    (hF : ∀ a a' : α, a ⊑ a' → F a ⊑ F a') {X' : ExceptT Stuck SetM (Result (α × Nat))}
    {e' : Ev (Except Stuck (Result (β × Nat)))} (he' : (Result.mapVal F <$> X').run e')
    (hne : Ev.NotStuck e') (hexh : e' ≠ .ok (.ok .fuelExhausted)) :
    ∃ e₀, X'.run e₀ ∧ Ev.NotStuck e₀ ∧ e₀ ≠ .ok (.ok .fuelExhausted) ∧
      ∀ src : Nat → ExceptT Stuck SetM (Result (α × Nat)),
        MemAllowed src e₀ → MemAllowed (fun N => Result.mapVal F <$> src N) e' := by
  have ub : ∀ src : Nat → ExceptT Stuck SetM (Result (α × Nat)),
      SomeUB src → SomeUB (fun N => Result.mapVal F <$> src N) := fun _ ⟨N, r, h⟩ =>
    ⟨N, r, (SetM.run_map _ _ _).2 (.inr (.inr ⟨r, h, rfl⟩))⟩
  rcases (SetM.run_map _ _ _).1 he' with ⟨r, hr, rfl⟩ | ⟨st, _, rfl⟩ | ⟨r, hr, rfl⟩
  · match r, hr with
    | .fuelExhausted, _ => exact absurd rfl hexh
    | .ret (a', k'), hr =>
      refine ⟨_, hr, (fun _ h => nomatch h), (fun h => nomatch h), ?_⟩
      rintro src (hu | ⟨N, a, k, hx, hle⟩)
      · exact .inl (ub src hu)
      · exact .inr ⟨N, F a, k, (SetM.run_map _ _ _).2 (.inl ⟨_, hx, rfl⟩), hF _ _ hle⟩
  · exact absurd rfl (hne st)
  · exact ⟨_, hr, (fun _ h => nomatch h), (fun h => nomatch h), ub⟩

/-- The target module runs each tail call as the source does: the source
and target functions a symbol names give the same results. -/
theorem MemCallsRefined.results {M M' : Module d} (hc : MemCallsRefined Mem unit M M')
    {s : Name} {g g' : Func d} (hg : M.func? s = some g) (hg' : M'.func? s = some g') :
    g'.results = g.results :=
  Module.results_of_calls hc.1 (fun _ _ bb => bb.results) hg hg'

/-- The target module can tail-call each symbol that the source can. -/
theorem MemCallsRefined.tailCallable {M M' : Module d} (hc : MemCallsRefined Mem unit M M') :
    ∀ ts rs as s, M.tailCallable ts rs as s = true → M'.tailCallable ts rs as s = true :=
  Module.tailCallable_of_calls hc.1 fun _ _ bb => ⟨bb.params, bb.results, bb.resultAttrs⟩

/-- A tail call of the target, on operands that refine the source's, from
memories that refine the source's, is a tail call of the source to the
same symbol on arguments that the target's refine, from memories that the
target's refine; or the source's rule that picks the callee hits UB. It
asks that the rule be monotone with memory, and that the target can
tail-call each symbol that the source can. -/
theorem Func.MemTailsAt.source {M M' : Module d} {f : Func d} {o : Operation d}
    {args args' : HVector toType (sig o.op)} (hr : args.Forall₂ TyRefinement.IsRefinedBy args')
    {S S' : Memories Mem unit} (hS : S ⊑ S')
    (hok : ∀ ts rs as s, M.tailCallable ts rs as s = true → M'.tailCallable ts rs as s = true)
    (hpm : callee? o.op = some .picked → OpMemPickMonotone (σ := Memories Mem unit) o.op)
    {n n' : Nat} {s : Name} {ts : List d.Ty} {cargs' : HVector toType ts}
    {S₁' : Memories Mem unit} (h : Func.MemTailsAt M' f o args' S' n s ts cargs' n' S₁') :
    (∃ (cargs : HVector toType ts) (S₁ : Memories Mem unit),
      Func.MemTailsAt M f o args S n s ts cargs n' S₁ ∧
        cargs.Forall₂ TyRefinement.IsRefinedBy cargs' ∧ S₁ ⊑ S₁') ∨
    (callee? o.op = some .picked ∧ ∃ r, DialectDenote.pick (m := StateT (Memories Mem unit) SetM)
      o.op (M.tailCallable (sig o.op).tail f.results f.resultAttrsAll) args S (.ub r)) := by
  cases h with
  | fixed hc => exact .inl ⟨args, S, .fixed hc, hr, hS⟩
  | picked hc hs =>
    obtain ⟨e, he, hle⟩ := hpm hc _ _ (hok _ _ _) args args' hr S S' hS _ hs
    match e, he, hle with
    | .ok (_, S₁), he, ⟨rfl, hS₁⟩ => exact .inl ⟨args.tail, S₁, .picked hc he, hr.tail, hS₁⟩
    | .ub r, he, _ => exact .inr ⟨hc, r, he⟩

end Koan
