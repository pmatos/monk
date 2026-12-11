import Koan.Execution.CallsAt

/-!
# The callee of a tail call

A proper tail call is a terminator that calls a function (ADR-2026-11-09-1553).
Like a call (the previous section), it names its callee or its rule picks
the callee when it runs. Either way it then calls one symbol on some
arguments, with the steps it leaves, in its caller's place. This section
names that symbol and those arguments once, as the previous section does
for a call:

* a tail call that names its callee calls it on its operands, of its
  operand types, with the steps that the op leaves;
* a tail call whose callee is picked calls the symbol that its rule picks
  on its operands but the first, after one more step. Its rule is given the
  test of the symbols the module can tail-call from the caller, the
  functions of the module that take those operands, give the caller's
  result types and mark them as the caller does (`Module.tailCallable`).

When the operands of a tail call that picks its callee refine others, and
the target module can tail-call each symbol that the source can, a
monotone rule picks, on the target's operands, a symbol that it picks on
the source's, or is UB on the source's.
-/

namespace Koan

open SetM

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d SetM]

/-- The tail call `o` of the function `f`, on the operands `args`, with `n`
steps left after its own, calls the symbol `s` on the arguments `cargs`, of
the types `ts`, with `n'` steps left for the callee: a callee that `o`
names, on its operands, with the steps that `o` leaves; or one that its rule
picks among the functions the module can tail-call from `f`, on its
operands but the first, after one more step. -/
inductive Func.TailsAt (M : Module d) (f : Func d) (o : Operation d)
    (args : HVector toType (sig o.op)) : Nat → Name → (ts : List d.Ty) → HVector toType ts → Nat →
    Prop
  | fixed {n : Nat} {s : Name} : callee? o.op = some (.fixed s) →
      Func.TailsAt M f o args n s (sig o.op) args n
  | picked {n : Nat} {s : Name} : callee? o.op = some .picked →
      DialectDenote.pick (m := SetM) o.op (M.tailCallable (sig o.op).tail f.results f.resultAttrsAll) args (.ok s) →
      Func.TailsAt M f o args (n + 1) s (sig o.op).tail args.tail n

variable {M : Module d} {f : Func d} {o : Operation d} {args : HVector toType (sig o.op)}
  {n n' : Nat} {s : Name} {ts : List d.Ty} {cargs : HVector toType ts}

/-- A tail call leaves its callee at most the steps that its op leaves, and
at least all but one. -/
theorem Func.TailsAt.le (h : Func.TailsAt M f o args n s ts cargs n') : n' ≤ n ∧ n ≤ n' + 1 := by
  cases h with
  | fixed _ => exact ⟨Nat.le_refl _, Nat.le_succ _⟩
  | picked _ _ => exact ⟨Nat.le_succ _, Nat.le_refl _⟩

/-- A tail call with `j` more steps left after its op leaves its callee `j`
more. -/
theorem Func.TailsAt.up (j : Nat) (h : Func.TailsAt M f o args n s ts cargs n') :
    Func.TailsAt M f o args (n + j) s ts cargs (n' + j) := by
  cases h with
  | fixed hc => exact .fixed hc
  | picked hc hs => rw [Nat.add_right_comm]; exact .picked hc hs

/-- A tail call with `j` more steps left after its op calls the same symbol
on the same arguments with `j` fewer steps left for its callee, unless its
callee is picked and its op leaves no step for the call. -/
theorem Func.TailsAt.down {k j : Nat} (h : Func.TailsAt M f o args (k + j) s ts cargs n') :
    (∃ n'', n' = n'' + j ∧ Func.TailsAt M f o args k s ts cargs n'') ∨
      (k = 0 ∧ callee? o.op = some .picked ∧
        DialectDenote.pick (m := SetM) o.op (M.tailCallable (sig o.op).tail f.results f.resultAttrsAll) args
          (.ok s)) := by
  generalize hm : k + j = m at h
  cases h with
  | fixed hc => exact .inl ⟨k, hm.symm, .fixed hc⟩
  | picked hc hs =>
    cases k with
    | zero => exact .inr ⟨rfl, hc, hs⟩
    | succ k => exact .inl ⟨k, by omega, .picked hc hs⟩

/-- A tail call at one budget calls the same symbol on the same arguments
at every budget at which its op leaves the callee `m` steps. -/
theorem Func.TailsAt.at (h : Func.TailsAt M f o args n s ts cargs n') (m : Nat) :
    Func.TailsAt M f o args (m + (n - n')) s ts cargs m := by
  cases h with
  | fixed hc => rw [Nat.sub_self, Nat.add_zero]; exact .fixed hc
  | picked hc hs => rw [show _ + 1 - _ = 1 by omega]; exact .picked hc hs

/-- A tail call that leaves its callee fewer steps than its op leaves picks
its callee. -/
theorem Func.TailsAt.picked_of_lt (h : Func.TailsAt M f o args n s ts cargs n') (hlt : n' < n) :
    callee? o.op = some .picked ∧
      DialectDenote.pick (m := SetM) o.op (M.tailCallable (sig o.op).tail f.results f.resultAttrsAll) args
        (.ok s) := by
  cases h with
  | fixed _ => exact absurd hlt (Nat.lt_irrefl _)
  | picked hc hs => exact ⟨hc, hs⟩

/-- A tail call's op names its callee or picks it. -/
theorem Func.TailsAt.callee (h : Func.TailsAt M f o args n s ts cargs n') :
    callee? o.op = some (.fixed s) ∨ callee? o.op = some .picked := by
  cases h with
  | fixed hc => exact .inl hc
  | picked hc _ => exact .inr hc

variable [TyRefinement d.Ty]

/-- A tail call of the target, on operands that refine the source's, is a
tail call of the source to the same symbol, with the same steps, on
arguments that the target's refine; or the source's rule that picks the
callee hits UB. It asks that the rule be monotone, and that the target can
tail-call each symbol that the source can. -/
theorem Func.TailsAt.source {M M' : Module d} {f : Func d} {o : Operation d}
    {args args' : HVector toType (sig o.op)} (hr : args.Forall₂ TyRefinement.IsRefinedBy args')
    (hok : ∀ ts rs as s, M.tailCallable ts rs as s = true → M'.tailCallable ts rs as s = true)
    (hpm : callee? o.op = some .picked → PickMonotone o.op)
    {n n' : Nat} {s : Name} {ts : List d.Ty} {cargs' : HVector toType ts}
    (h : Func.TailsAt M' f o args' n s ts cargs' n') :
    (∃ cargs : HVector toType ts, Func.TailsAt M f o args n s ts cargs n' ∧
      cargs.Forall₂ TyRefinement.IsRefinedBy cargs') ∨
    (callee? o.op = some .picked ∧ ∃ r, DialectDenote.pick (m := SetM) o.op
      (M.tailCallable (sig o.op).tail f.results f.resultAttrsAll) args (.ub r)) := by
  cases h with
  | fixed hc => exact .inl ⟨args, .fixed hc, hr⟩
  | picked hc hs =>
    obtain ⟨e, he, hle⟩ := hpm hc _ _ (hok _ _ _) args args' hr _ hs
    match e, he, hle with
    | .ok _, he, rfl => exact .inl ⟨args.tail, .picked hc he, hr.tail⟩
    | .ub r, he, _ => exact .inr ⟨hc, r, he⟩

end Koan
