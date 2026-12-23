import Koan.Execution.MemoryBlackBox

/-!
# A tail call's callee, refined with memory

A tail call runs its callee in its caller's place (ADR-2026-11-09-1553):
from the memories with the caller's frame left and a fresh one entered,
which the callee keeps; the call that began the chain of tail calls leaves
it (#53's stage 3b). There the callee receives its arguments through their
places, and its ops run on them (`Func.memTail_iff`). So a tail call of the
same function in the target is allowed by the source's as the callee's ops
are, when the places are monotone with memory, from the memories with the
caller's frame left, which keeps refinement, as entering a frame does. When its places do the
default, a call from those memories is the tail call's callee with its frame then left
(`Func.memCall_eq_tail`): a black box speaks of the memories after that
frame is left, so a tail call of a black box is allowed only once the
callee's frame is left, which the call that began the chain does. Besides:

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
/-- With the default hooks at the callee's places, a call from the memories with the caller's
frame left is a tail call's callee from the caller's memories, each return
then leaving the callee's frame. -/
theorem Func.memCall_eq_tail {g : Func d} (hg : g.HooksDefaultAt (StateT (Memories Mem unit) SetM))
    (M : Module d) (n : Nat) {args : List (DVal d)} {body : List (Operation d)}
    {genv : Env d} (hen : g.enter args = .ok (body, genv)) (S : Memories Mem unit) :
    Func.memCall M n g args body S.exit =
      Result.mapVal (fun p : List (DVal d) × Memories Mem unit => (p.1, p.2.exit)) <$>
        Func.memTail M n g args body S := by
  rw [Func.memTail_eq_default hg M n hen]
  show runFrom (Func.callBody _ g args body) S.exit = _
  rw [Func.callBody_defaults_at hg hen, runFrom_inFrame]

/-! # Allowed once the memories are mapped -/

/-- The values a run returns, with `F` applied to its memories. -/
abbrev outMem (F : Memories Mem unit → Memories Mem unit) (p : List (DVal d) × Memories Mem unit) :
    List (DVal d) × Memories Mem unit :=
  (p.1, F p.2)

/-- A path with `F` applied to the memories it returns with. -/
def Ev.outMem (F : Memories Mem unit → Memories Mem unit) :
    Ev (Except Stuck (Result ((List (DVal d) × Memories Mem unit) × Nat))) →
      Ev (Except Stuck (Result ((List (DVal d) × Memories Mem unit) × Nat)))
  | .ok (.ok (.ret ((vs, S), k))) => .ok (.ok (.ret ((vs, F S), k)))
  | e => e

/-- The source allows the target's path once `F` maps the memories each
returns with: it hits UB at some budget, or, for a return, it returns at
some budget values that refine the target's, with memories that, mapped by
`F`, refine the target's mapped. With the identity this is `MemAllowed`
(`MemAllowedOut.id_iff`). With `Memories.exit` it compares memories once
the innermost frame is left, which is all a black box speaks of; a tail
call's callee keeps its frame, which the call that began the chain leaves
(#53's stage 3b). -/
def MemAllowedOut (F : Memories Mem unit → Memories Mem unit)
    (src : Nat → ExceptT Stuck SetM (Result ((List (DVal d) × Memories Mem unit) × Nat))) :
    Ev (Except Stuck (Result ((List (DVal d) × Memories Mem unit) × Nat))) → Prop
  | .ok (.ok (.ret ((vs', S'), _))) =>
    SomeUB src ∨ ∃ N vs S k, (src N).run (.ok (.ok (.ret ((vs, S), k)))) ∧ vs ⊑ vs' ∧ F S ⊑ F S'
  | .ub _ => SomeUB src
  | _ => True

section

variable {F : Memories Mem unit → Memories Mem unit}
  {src c : Nat → ExceptT Stuck SetM (Result ((List (DVal d) × Memories Mem unit) × Nat))}
  {e : Ev (Except Stuck (Result ((List (DVal d) × Memories Mem unit) × Nat)))}

omit [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d (StateT (Memories Mem unit) SetM)] in
/-- UB at some budget allows every path. -/
theorem MemAllowedOut.of_someUB (h : SomeUB src) : ∀ e, MemAllowedOut F src e
  | .ok (.ok (.ret ((_, _), _))) => .inl h
  | .ub _ => h
  | .ok (.ok .fuelExhausted) | .ok (.error _) => trivial

omit [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d (StateT (Memories Mem unit) SetM)] in
/-- A path that runs out of fuel or is stuck is allowed by every source. -/
theorem MemAllowedOut.of_not (h : ¬ (Ev.NotStuck e ∧ e ≠ .ok (.ok .fuelExhausted))) :
    MemAllowedOut F src e := by
  match e with
  | .ok (.ok .fuelExhausted) | .ok (.error _) => trivial
  | .ok (.ok (.ret ((_, _), _))) => exact (h ⟨(fun _ h => nomatch h), (fun h => nomatch h)⟩).elim
  | .ub _ => exact (h ⟨(fun _ h => nomatch h), (fun h => nomatch h)⟩).elim

omit [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d (StateT (Memories Mem unit) SetM)] in
/-- A path allowed by the rest of a run is allowed by the whole, when every
way that the rest ends at the budget `N` is a way that the whole ends at
`N₀ + N + 1`, with `k` more steps left on a return. -/
theorem MemAllowedOut.of_step {k : Nat} (N₀ : Nat)
    (hstep : ∀ N x, Ev.NotStuck x → x ≠ .ok (.ok .fuelExhausted) → (c N).run x →
      (src (N₀ + N + 1)).run (x.addLeft k)) :
    MemAllowedOut F c e → MemAllowedOut F src e := by
  match e with
  | .ok (.ok .fuelExhausted) | .ok (.error _) => exact fun _ => trivial
  | .ub _ =>
    rintro ⟨N, r, h⟩
    exact ⟨_, r, hstep N (.ub r) (fun _ h => nomatch h) (fun h => nomatch h) h⟩
  | .ok (.ok (.ret ((_, _), _))) =>
    rintro (⟨N, r, h⟩ | ⟨N, vs, S, i, h, hv, hS⟩)
    · exact .inl ⟨_, r, hstep N (.ub r) (fun _ h => nomatch h) (fun h => nomatch h) h⟩
    · exact .inr ⟨_, vs, S, i + k, hstep N (.ok (.ok (.ret ((vs, S), i)))) (fun _ h => nomatch h)
        (fun h => nomatch h) h, hv, hS⟩

omit [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d (StateT (Memories Mem unit) SetM)] in
/-- A path allowed by one source is allowed by another that has each of the
first's paths at the same budget. -/
theorem MemAllowedOut.of_runs (hrun : ∀ N x, (c N).run x → (src N).run x) :
    MemAllowedOut F c e → MemAllowedOut F src e := by
  match e with
  | .ok (.ok .fuelExhausted) | .ok (.error _) => exact fun _ => trivial
  | .ub _ => exact fun ⟨N, r, h⟩ => ⟨N, r, hrun N _ h⟩
  | .ok (.ok (.ret ((_, _), _))) =>
    rintro (⟨N, r, h⟩ | ⟨N, vs, S, i, h, hv, hS⟩)
    · exact .inl ⟨N, r, hrun N _ h⟩
    · exact .inr ⟨N, vs, S, i, hrun N _ h, hv, hS⟩

omit [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d (StateT (Memories Mem unit) SetM)] in
/-- With the identity, a source allows a path once the memories are mapped
exactly when it allows it. -/
theorem MemAllowedOut.id_iff : MemAllowedOut id src e ↔ MemAllowed src e := by
  match e with
  | .ok (.ok (.ret ((_, _), _))) =>
    constructor
    · rintro (h | ⟨N, vs, S, k, h, hv, hS⟩)
      · exact .inl h
      · exact .inr ⟨N, (vs, S), k, h, hv, hS⟩
    · rintro (h | ⟨N, ⟨vs, S⟩, k, h, hvS⟩)
      · exact .inl h
      · exact .inr ⟨N, vs, S, k, h, hvS.1, hvS.2⟩
  | .ub _ => exact Iff.rfl
  | .ok (.ok .fuelExhausted) | .ok (.error _) => exact Iff.rfl

omit [DecidableEq Mem] [TyRefinement d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d (StateT (Memories Mem unit) SetM)] in
/-- A path of a run is, with `F` applied to the memories it returns with, a
path of the run so mapped. -/
theorem run_outMem {X : ExceptT Stuck SetM (Result ((List (DVal d) × Memories Mem unit) × Nat))}
    (h : X.run e) : (Result.mapVal (outMem F) <$> X).run (Ev.outMem F e) := by
  match e, h with
  | .ok (.ok (.ret ((_, _), _))), h => exact (SetM.run_map _ _ _).2 (.inl ⟨_, h, rfl⟩)
  | .ok (.ok .fuelExhausted), h => exact (SetM.run_map _ _ _).2 (.inl ⟨_, h, rfl⟩)
  | .ok (.error _), h => exact (SetM.run_map _ _ _).2 (.inr (.inl ⟨_, h, rfl⟩))
  | .ub _, h => exact (SetM.run_map _ _ _).2 (.inr (.inr ⟨_, h, rfl⟩))

omit [DecidableEq Mem] [TyRefinement d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d (StateT (Memories Mem unit) SetM)] in
/-- A path of a run whose memories are mapped by `F` is the mapped path of
one of the run's. -/
theorem run_outMem_inv {X : ExceptT Stuck SetM (Result ((List (DVal d) × Memories Mem unit) × Nat))}
    (h : (Result.mapVal (outMem F) <$> X).run e) : ∃ e₀, X.run e₀ ∧ e = Ev.outMem F e₀ := by
  rcases (SetM.run_map _ _ _).1 h with ⟨r, hr, rfl⟩ | ⟨st, hs, rfl⟩ | ⟨r, hr, rfl⟩
  · match r, hr with
    | .ret ((_, _), _), hr => exact ⟨_, hr, rfl⟩
    | .fuelExhausted, hr => exact ⟨_, hr, rfl⟩
  · exact ⟨_, hs, rfl⟩
  · exact ⟨_, hr, rfl⟩

omit [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d (StateT (Memories Mem unit) SetM)] in
/-- A source allows a path once the memories are mapped by `F` when the
source so mapped allows the mapped path. -/
theorem MemAllowedOut.of_map
    (h : MemAllowed (fun N => Result.mapVal (outMem F) <$> src N) (Ev.outMem F e)) :
    MemAllowedOut F src e := by
  have ub : SomeUB (fun N => Result.mapVal (outMem F) <$> src N) → SomeUB src :=
    fun ⟨N, r, hN⟩ => ⟨N, r, by
      rcases (SetM.run_map _ _ _).1 hN with ⟨_, _, he⟩ | ⟨_, _, he⟩ | ⟨_, hu, he⟩
      · cases he
      · cases he
      · cases he
        exact hu⟩
  match e, h with
  | .ok (.ok (.ret ((_, _), _))), .inl hu => exact .inl (ub hu)
  | .ok (.ok (.ret ((_, _), _))), .inr ⟨N, a, k, hN, ha⟩ =>
    rcases (SetM.run_map _ _ _).1 hN with ⟨r, hr, he⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩
    · match r, hr, he with
      | .ret ((vs, S), _), hr, he =>
        cases he
        exact .inr ⟨N, vs, S, k, hr, ha.1, ha.2⟩
    · cases he
    · cases he
  | .ub _, hu => exact ub hu
  | .ok (.ok .fuelExhausted), _ | .ok (.error _), _ => trivial

omit [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d (StateT (Memories Mem unit) SetM)] in
/-- A source that allows a path once the memories are mapped by `F`, so
mapped, allows the mapped path. -/
theorem MemAllowedOut.to_map (h : MemAllowedOut F src e) :
    MemAllowed (fun N => Result.mapVal (outMem F) <$> src N) (Ev.outMem F e) := by
  have ub : SomeUB src → SomeUB (fun N => Result.mapVal (outMem F) <$> src N) :=
    fun ⟨N, r, hN⟩ => ⟨N, r, (SetM.run_map _ _ _).2 (.inr (.inr ⟨r, hN, rfl⟩))⟩
  match e, h with
  | .ok (.ok (.ret ((_, _), _))), .inl hu => exact .inl (ub hu)
  | .ok (.ok (.ret ((_, _), _))), .inr ⟨N, vs, S, k, hN, hv, hS⟩ =>
    exact .inr ⟨N, (vs, F S), k, (SetM.run_map _ _ _).2 (.inl ⟨_, hN, rfl⟩), hv, hS⟩
  | .ub _, hu => exact ub hu
  | .ok (.ok .fuelExhausted), _ | .ok (.error _), _ => trivial

omit [DecidableEq Mem] [TyRefinement d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d (StateT (Memories Mem unit) SetM)] in
/-- Mapping keeps a path that is not stuck and does not run out of fuel so. -/
theorem Ev.outMem_good (hne : Ev.NotStuck e) (hexh : e ≠ .ok (.ok .fuelExhausted)) :
    Ev.NotStuck (Ev.outMem F e) ∧ Ev.outMem F e ≠ .ok (.ok .fuelExhausted) := by
  match e with
  | .ok (.ok (.ret ((_, _), _))) => exact ⟨(fun _ h => nomatch h), (fun h => nomatch h)⟩
  | .ub _ => exact ⟨(fun _ h => nomatch h), (fun h => nomatch h)⟩
  | .ok (.ok .fuelExhausted) => exact absurd rfl hexh
  | .ok (.error st) => exact absurd rfl (hne st)

end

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
