import Koan.Execution.TracePaths

/-!
# The callee of a traced tail call

A proper tail call runs its callee in its caller's place
(ADR-2026-11-09-1553): in the traced layer, from the traced state with the
caller's frame left and a fresh one entered, which the callee keeps for
the call that began the chain to leave, once the callee receives its
arguments through their places (`Func.traceTail`). Like a call (`Func.TCallsAt`), a tail
call calls one symbol on some arguments, with the steps it leaves
(`Func.TTailsAt`): the callee that its op names, on its operands, from the
traced state it starts from, or the symbol that its rule picks among the
functions the module can tail-call from the caller (`Module.tailCallable`),
on its operands but the first, from the traced state the rule ends with,
after the acts the rule shows and one more step. These facts say how those
steps change with the steps the op leaves.
-/

namespace Koan

open Memory

variable {B α ε : Type}

variable {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem]

/-- A tail call's callee, in the traced layer, runs from the traced state
with the caller's frame left and a fresh one entered, and keeps that frame:
the call that began the chain of tail calls leaves it. -/
theorem TraceM.run_inTail (x : ExceptT ε (TraceM B (TraceState Mem unit)) α)
    (s : TraceState Mem unit) (e : TraceEnd B (TraceState Mem unit) (Except ε α)) :
    (inTail x).run s e ↔ x.run { s with mem := s.mem.exit.enter } e :=
  Iff.rfl

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d (TraceM B (TraceState Mem unit))]
  [DialectExtCall d (TraceM B (TraceState Mem unit))]

omit [DialectCall d] [DialectExtCall d (TraceM B (TraceState Mem unit))] in
/-- With the default hooks at the callee's places, the paths of what a tail
call does once its callee is entered are those of its callee's body from
the traced state with the caller's frame left and a fresh one entered. -/
theorem Func.tailBody_traceRun_default
    {run : Func d → Env d → List (Operation d) →
      ExceptT Stuck (TraceM B (TraceState Mem unit)) (Result (List (DVal d) × Nat))}
    {g : Func d} (hg : g.HooksDefaultAt (TraceM B (TraceState Mem unit))) {args : List (DVal d)} {body : List (Operation d)} {genv : Env d}
    (hen : g.enter args = .ok (body, genv)) {s : TraceState Mem unit}
    {e : TraceEnd B (TraceState Mem unit) (Except Stuck (Result (List (DVal d) × Nat)))} :
    (Func.tailBody run g args body).run s e ↔
      (run g genv body).run { s with mem := s.mem.exit.enter } e := by
  rw [Func.tailBody_defaults_at hg hen]
  exact TraceM.run_inTail _ _ _

variable (B) in
/-- The run in the traced layer of a tail call of `g` on `args`, once its
callee is entered at its entry block's ops `body`, from the traced state
`s`, in its caller's place: from `s` with the caller's frame left and a
fresh one entered, the callee receives its arguments through their places
(#53's stage 3b), and its ops run on them in that frame, which it keeps. -/
abbrev Func.traceTail (M : Module d) (n : Nat) (g : Func d) (args : List (DVal d))
    (body : List (Operation d)) (s : TraceState Mem unit) :
    Paths (TraceEnd B (TraceState Mem unit) (Except Stuck (Result (List (DVal d) × Nat)))) :=
  (Func.tailOps (m := TraceM B (TraceState Mem unit)) M n g args body).run s

/-- The paths of a traced tail call, once its callee is entered: UB where
its callee receives its arguments, from the traced state with the caller's
frame left and a fresh one entered; or a path of its callee's ops on what
it receives, after the acts of receiving it. -/
theorem Func.traceTail_iff {M : Module d} {n : Nat} {g : Func d} {args : List (DVal d)}
    {body : List (Operation d)} {s : TraceState Mem unit}
    {e : TraceEnd B (TraceState Mem unit) (Except Stuck (Result (List (DVal d) × Nat)))} :
    Func.traceTail B M n g args body s e ↔
      (∃ r t, enterArgs (m := TraceM B (TraceState Mem unit)) g.paramAttrsAll args
        { s with mem := s.mem.exit.enter } (.error (r, t)) ∧ e = .error (r, t)) ∨
      ∃ args' t₁ s₁ e₁, enterArgs (m := TraceM B (TraceState Mem unit)) g.paramAttrsAll args
          { s with mem := s.mem.exit.enter } (.ok (args', t₁, s₁)) ∧
        (Func.runOps (m := TraceM B (TraceState Mem unit)) M n g (g.bindParams args') body).run
          s₁ e₁ ∧ e = e₁.after t₁ := by
  show (Func.tailBody (m := TraceM B (TraceState Mem unit)) _ g args body).run s e ↔ _
  rw [Func.tailBody, TraceM.run_inTail, TraceM.run_lift_bind, or_comm]

/-- With the default hooks at the callee's places, the paths of a traced
tail call, once its callee is entered, are those of its ops from the traced
state with the caller's frame left and a fresh one entered. -/
theorem Func.traceTail_iff_default
    {M : Module d} {n : Nat} {g : Func d} (hg : g.HooksDefaultAt (TraceM B (TraceState Mem unit)))
    {args : List (DVal d)} {body : List (Operation d)}
    {genv : Env d} (hen : g.enter args = .ok (body, genv)) {s : TraceState Mem unit}
    {e : TraceEnd B (TraceState Mem unit) (Except Stuck (Result (List (DVal d) × Nat)))} :
    Func.traceTail B M n g args body s e ↔
      (Func.runOps (m := TraceM B (TraceState Mem unit)) M n g genv body).run
        { s with mem := s.mem.exit.enter } e :=
  Func.tailBody_traceRun_default hg hen

/-- With the default hooks at the callee's places, a traced tail call, once
its callee is entered, is at every budget the run of its callee's ops from
the traced state with the caller's frame left and a fresh one entered. -/
theorem Func.traceTail_eq_default
    {M : Module d} {g : Func d} (hg : g.HooksDefaultAt (TraceM B (TraceState Mem unit))) {args : List (DVal d)} {body : List (Operation d)}
    {genv : Env d} (hen : g.enter args = .ok (body, genv)) (s : TraceState Mem unit) :
    (fun N => Func.traceTail B M N g args body s) = fun N =>
      (Func.runOps (m := TraceM B (TraceState Mem unit)) M N g genv body).run
        { s with mem := s.mem.exit.enter } :=
  funext fun _ => funext fun _ => propext (Func.traceTail_iff_default hg hen)

/-- The tail call `o` of the function `f`, on the operands `args`, from the
traced state `s`, with `n` steps left after its own, calls the symbol `sym`
on the arguments `cargs`, of the types `ts`, with `n'` steps left for the
callee, from the traced state `s₁`, after the acts `t₀`: a callee that `o`
names, on its operands, from `s`, with the steps that `o` leaves, after no
act; or one that its rule picks among the functions the module can
tail-call from `f`, on its operands but the first, from the traced state
the rule ends with, after the acts it shows and one more step. -/
inductive Func.TTailsAt (M : Module d) (f : Func d) (o : Operation d)
    (args : HVector toType (sig o.op)) (s : TraceState Mem unit) :
    Nat → Name → (ts : List d.Ty) → HVector toType ts → Nat → List B → TraceState Mem unit → Prop
  | fixed {n : Nat} {sym : Name} : callee? o.op = some (.fixed sym) →
      Func.TTailsAt M f o args s n sym (sig o.op) args n [] s
  | picked {n : Nat} {sym : Name} {t : List B} {s₁ : TraceState Mem unit} :
      callee? o.op = some .picked →
      DialectDenote.pick (m := TraceM B (TraceState Mem unit)) o.op
        (M.tailCallable (sig o.op).tail f.results f.resultAttrsAll) args s (.ok (sym, t, s₁)) →
      Func.TTailsAt M f o args s (n + 1) sym (sig o.op).tail args.tail n t s₁

variable {M : Module d} {f : Func d} {o : Operation d} {args : HVector toType (sig o.op)}
  {s s₁ : TraceState Mem unit} {n n' : Nat} {sym : Name} {ts : List d.Ty}
  {cargs : HVector toType ts} {t₀ : List B}

omit [DecidableEq Mem] [DialectExtCall d (TraceM B (TraceState Mem unit))] in
/-- A tail call leaves its callee at most the steps that its op leaves, and
at least all but one. -/
theorem Func.TTailsAt.le (h : Func.TTailsAt M f o args s n sym ts cargs n' t₀ s₁) :
    n' ≤ n ∧ n ≤ n' + 1 := by
  cases h with
  | fixed => exact ⟨Nat.le_refl _, Nat.le_succ _⟩
  | picked => exact ⟨Nat.le_succ _, Nat.le_refl _⟩

omit [DecidableEq Mem] [DialectExtCall d (TraceM B (TraceState Mem unit))] in
/-- A tail call with `j` more steps left after its op leaves its callee `j`
more. -/
theorem Func.TTailsAt.up (j : Nat) (h : Func.TTailsAt M f o args s n sym ts cargs n' t₀ s₁) :
    Func.TTailsAt M f o args s (n + j) sym ts cargs (n' + j) t₀ s₁ := by
  cases h with
  | fixed hc => exact .fixed hc
  | picked hc hs => rw [Nat.add_right_comm]; exact .picked hc hs

omit [DecidableEq Mem] [DialectExtCall d (TraceM B (TraceState Mem unit))] in
/-- A tail call with `j` more steps left after its op makes the same call
with `j` fewer steps left for its callee, unless its callee is picked and
its op leaves no step for the call. -/
theorem Func.TTailsAt.down {k j : Nat}
    (h : Func.TTailsAt M f o args s (k + j) sym ts cargs n' t₀ s₁) :
    (∃ n'', n' = n'' + j ∧ Func.TTailsAt M f o args s k sym ts cargs n'' t₀ s₁) ∨
      (k = 0 ∧ callee? o.op = some .picked ∧
        DialectDenote.pick (m := TraceM B (TraceState Mem unit)) o.op
          (M.tailCallable (sig o.op).tail f.results f.resultAttrsAll) args s (.ok (sym, t₀, s₁))) := by
  generalize hm : k + j = m at h
  cases h with
  | fixed hc => exact .inl ⟨k, hm.symm, .fixed hc⟩
  | picked hc hs =>
    cases k with
    | zero => exact .inr ⟨rfl, hc, hs⟩
    | succ k => exact .inl ⟨k, by omega, .picked hc hs⟩

omit [DecidableEq Mem] [DialectExtCall d (TraceM B (TraceState Mem unit))] in
/-- A tail call at one budget makes the same call at every budget at which
its op leaves the call `m` steps. -/
theorem Func.TTailsAt.at (h : Func.TTailsAt M f o args s n sym ts cargs n' t₀ s₁) (m : Nat) :
    Func.TTailsAt M f o args s (m + (n - n')) sym ts cargs m t₀ s₁ := by
  cases h with
  | fixed hc => rw [Nat.sub_self, Nat.add_zero]; exact .fixed hc
  | picked hc hs => rw [show _ + 1 - _ = 1 by omega]; exact .picked hc hs

omit [DecidableEq Mem] [DialectExtCall d (TraceM B (TraceState Mem unit))] in
/-- A tail call that leaves its callee fewer steps than its op leaves picks
its callee. -/
theorem Func.TTailsAt.picked_of_lt (h : Func.TTailsAt M f o args s n sym ts cargs n' t₀ s₁)
    (hlt : n' < n) : callee? o.op = some .picked ∧
      DialectDenote.pick (m := TraceM B (TraceState Mem unit)) o.op
        (M.tailCallable (sig o.op).tail f.results f.resultAttrsAll) args s (.ok (sym, t₀, s₁)) := by
  cases h with
  | fixed => exact absurd hlt (Nat.lt_irrefl _)
  | picked hc hs => exact ⟨hc, hs⟩

end Koan
