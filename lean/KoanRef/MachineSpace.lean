import KoanRef.Machine
import Koan.Execution.EnvRefine

/-!
# The space promise of the machine

A proper tail call replaces its caller's frame instead of adding one
(ADR-2026-11-09-1553; frame depth is in `Koan.Memory.Frames`): the machine runs
a tail call with the stack of callers of its caller (`Cur.tail`), and only
a call that is not a tail call pushes a caller that waits for it. So in a
module whose calls are all tail calls (`Module.TailCallsOnly`), no state
that the machine reaches has a caller that waits, whatever the fuel:
`Machine.reaches_noCaller` follows the machine from the state that a run
starts from (`Machine.start_tailOnly`) through each choice it stops at, and
`Machine.pauseWith_keeps` says that each step on the way keeps the stack
empty. The machine thus runs a chain of tail calls in the space of its
first caller.
-/

namespace KoanRef.Machine

open Koan Memory Bindings

variable {d : Dialect} [TyDenote d.Ty]

/-- An op that is not a terminator calls no function: the function's only
calls are tail calls. -/
def Func.TailCallsOnly [DialectSignature d] [DialectCall d] (f : Func d) : Prop :=
  ∀ b ∈ f.blocks, ∀ o ∈ b.body, isTerminator o.op = false → callee? o.op = none

/-- Every call of every function of the module is a tail call. -/
def Module.TailCallsOnly [DialectSignature d] [DialectCall d] (M : Module d) : Prop :=
  ∀ g ∈ M.funcs, Func.TailCallsOnly g

variable [DialectSignature d] [DialectCall d] {ε σ : Type}

/-- A state of the machine runs a function whose only calls are tail calls,
from ops of which none is a call that is not a tail call, and is not in a
call that is not one. -/
def Cur.TailOnly : Cur d ε σ → Prop
  | .ops _ f _ os _ | .den _ f _ _ os _ =>
    Func.TailCallsOnly f ∧ ∀ o ∈ os, isTerminator o.op = false → callee? o.op = none
  | .ex _ f _ _ _ _ => Func.TailCallsOnly f
  | .pk .. | .call .. => False
  | .ret .. | .tail .. | .tpk .. => True

variable [DecidableEq d.Ty]

omit [DialectSignature d] [DialectCall d] in
/-- Where a jump goes is a block of the function. -/
theorem jump_mem {f : Func d} {env env' : Bindings d} {succs : List Succ} {i : Nat}
    {b : Block d} (h : Bindings.jump f env succs i = .ok (b, env')) : b ∈ f.blocks := by
  have hf := jump_fits (agrees_toEnv env) f succs i
  rw [h] at hf
  obtain ⟨E, hE, -⟩ := hf.ok
  obtain ⟨_, _, -, hb, -⟩ := Func.jump_eq_ok hE
  exact List.mem_of_find?_eq_some hb

omit [DialectSignature d] [DialectCall d] in
/-- A function is entered at the ops of one of its blocks. -/
theorem enter_mem {f : Func d} {ts : List d.Ty} {args : HVector toType ts}
    {body : List (Operation d)} {env : Bindings d} (h : Bindings.enter f args = .ok (body, env)) :
    ∃ b ∈ f.blocks, b.body = body := by
  have hf := enter_fits f args
  rw [h] at hf
  obtain ⟨E, hE, -⟩ := hf.ok
  obtain ⟨e, he, -, -, hp⟩ := Func.enter_eq_ok hE
  exact ⟨e, List.mem_of_mem_head? he, (Prod.mk.inj hp).1.symm⟩

variable {N : Type} [DecidableEq N] {unit : N → Nat}
  [DialectDenote d (StateT (Memories N unit) (ChoiceTree ε))] {R : Type}

/-- Where the machine pauses, no caller waits, and the state it goes on from
runs only tail calls: each state that a choice goes on to. It never pauses
at an external call, which only a call that is not a tail call makes. -/
def Pause.Keeps {select : d.Op → Bool} : Pause d ε (Memories N unit) R select → Prop
  | .stopped (.choose _ _ k) => ∀ b, (k b).2 = [] ∧ (k b).1.TailOnly
  | .stopped (.leaf _) => True
  | .external .. => False
  | .operation .. => True

/-- In a module whose calls are all tail calls, the machine's steps from a
state that runs only tail calls, with no caller waiting, keep the stack of
callers empty up to where it pauses. -/
theorem pauseWith_keeps {M : Module d} (hM : Module.TailCallsOnly M) (select : d.Op → Bool)
    (fin : List (DVal d) → Nat → Memories N unit → R) (c : Cur d ε (Memories N unit))
    (st : List (Frame d)) : st = [] → c.TailOnly → (pauseWith select M fin c st).Keeps := by
  fun_induction pauseWith select M fin c st
  case case6 ih => exact fun hst hc => ih hst hc.1
  case case7 ih => exact fun hst _ => ih hst trivial
  case case8 ih => exact fun hst _ => ih hst trivial
  case case10 ih =>
    exact fun hst hc => ih hst ⟨hc.1, fun o' h => hc.2 o' (List.mem_cons_of_mem _ h)⟩
  case case11 _ _ _ o _ _ _ _ _ _ _ hT _ hc _ =>
    exact fun _ hc' => absurd (hc'.2 o List.mem_cons_self (Bool.of_not_eq_true hT)) (by simp [hc])
  case case12 _ _ _ o _ _ _ _ _ _ _ hT hc _ =>
    exact fun _ hc' => absurd (hc'.2 o List.mem_cons_self (Bool.of_not_eq_true hT)) (by simp [hc])
  case case22 ih => exact ih
  case case27 ih => exact fun hst _ => ih hst trivial
  case case29 _ _ _ _ _ _ _ _ _ _ hj ih => exact fun hst hc => ih hst ⟨hc, hc _ (jump_mem hj)⟩
  case case35 => exact fun hst => nomatch hst
  case case40 _ _ _ _ _ _ _ g hg _ _ _ he ih =>
    refine fun hst _ => ih hst ⟨hM g (List.mem_of_find?_eq_some hg), ?_⟩
    obtain ⟨b, hb, rfl⟩ := enter_mem he
    exact hM g (List.mem_of_find?_eq_some hg) b hb
  case case43 ih => exact fun hst _ => ih hst trivial
  all_goals first
    | exact fun _ _ => trivial
    | exact fun _ hc => hc.elim
    | exact fun hst hc _ => ⟨hst, hc⟩

/-- A state that the machine reaches from a state `p`: `p` itself, or a
state that a choice where it stops goes on to. -/
inductive Reaches (M : Module d) (fin : List (DVal d) → Memories N unit → R) :
    Cur d ε (Memories N unit) × List (Frame d) → Cur d ε (Memories N unit) × List (Frame d) → Prop
  | refl (p) : Reaches M fin p p
  | choose {p q : Cur d ε (Memories N unit) × List (Frame d)} {w : Nat} {kd : ChoiceKind}
      {k : BitVec w → Cur d ε (Memories N unit) × List (Frame d)} (b : BitVec w) :
      Reaches M fin p q → advance (ε := ε) (N := N) (unit := unit) M fin q.1 q.2 = .choose w kd k →
        Reaches M fin p (k b)

/-- The space promise of the machine: in a module whose calls are all tail
calls, no state that the machine reaches from a state that runs only tail
calls, with no caller waiting, has a caller that waits, whatever the fuel. -/
theorem reaches_noCaller {M : Module d} (hM : Module.TailCallsOnly M)
    {fin : List (DVal d) → Memories N unit → R} {c : Cur d ε (Memories N unit)}
    (hc : c.TailOnly) {q : Cur d ε (Memories N unit) × List (Frame d)}
    (h : Reaches M fin (c, []) q) : q.2 = [] ∧ q.1.TailOnly := by
  induction h with
  | refl => exact ⟨rfl, hc⟩
  | choose b _ hadv ih =>
    have hk := pauseWith_keeps hM (fun _ => false) (fun vs _ S => fin vs S) _ _ ih.1 ih.2
    unfold advance pause at hadv
    revert hk hadv
    generalize pauseWith (d := d) (ε := ε) (N := N) (unit := unit) (R := R) _ _ _ _ _ = p
    intro hadv hk
    match p, hk, hadv with
    | .stopped (.choose _ _ _), hk, hadv =>
      cases hadv
      exact hk b
    | .stopped (.leaf _), _, hadv => cases hadv
    | .external .., hk, _ => exact hk.elim
    | .operation _ _ _ _ _ _ _ _ hsel, _, _ => exact absurd hsel (by simp)

omit [DecidableEq N] [DialectDenote d (StateT (Memories N unit) (ChoiceTree ε))] in
/-- A run of a function of a module whose calls are all tail calls starts
from a state that runs only tail calls: the ops of its entry block. -/
theorem start_tailOnly {M : Module d} (hM : Module.TailCallsOnly M) {f : Func d}
    (hf : f ∈ M.funcs) {args : List (DVal d)} {body : List (Operation d)} {env : Env d}
    (hen : f.enter args = .ok (body, env)) (fuel : Nat) (S : Memories N unit) :
    (Cur.ops fuel f (Bindings.ofEnv env) body S : Cur d ε (Memories N unit)).TailOnly := by
  refine ⟨hM f hf, ?_⟩
  obtain ⟨e, he, -, -, hp⟩ := Func.enter_eq_ok hen
  rw [(Prod.mk.inj hp).1]
  exact hM f hf e (List.mem_of_mem_head? he)

end KoanRef.Machine
