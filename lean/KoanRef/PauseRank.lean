import KoanRef.RunModes

namespace KoanRef.Machine

open Koan Memory

variable {d : Dialect} [TyDenote d.Ty] [DialectSignature d] {ε σ R : Type}

/-- The op's remaining internal choice tree breaks ties between states of
one instruction. Fuel, the instruction's phase and the functions that wait
order all other steps. -/
def Cur.order (c : Cur d ε σ) (st : List (Wait d)) : Nat × Nat :=
  (c.weight st, match c with
    | .den _ _ _ _ _ t | .ex _ _ _ _ _ t | .pk _ _ _ _ _ _ t | .tpk _ _ _ t => treeSize t
    | .slot _ _ _ _ _ t | .arg _ _ _ t | .leave _ _ t => treeSize t
    | _ => 0)

/-- Every suspended continuation is smaller than the state from which the
machine reached the event or internal bit choice, with the functions that
waited for it. -/
def Pause.Earlier {select : d.Op → Bool} (p : Pause d ε σ R select) (c : Cur d ε σ)
    (st : List (Wait d)) : Prop := match p with
  | .operation n _ _ _ _ _ _ stack _ => 8 * n + 8 + 2 * stack.length < c.weight st
  | .external fr _ _ stack => 8 * fr.n + 1 + 2 * stack.length < c.weight st
  | .stopped (.choose _ _ k) => ∀ b, Prod.Lex (· < ·) (· < ·) ((k b).1.order (k b).2) (c.order st)
  | .stopped (.leaf _) => True

/-- An instruction that decreased the primary measure preserves that bound
regardless of the next operation's tree. -/
theorem Pause.Earlier.step {select : d.Op → Bool} {p : Pause d ε σ R select} {c c' : Cur d ε σ}
    {st st' : List (Wait d)} (h : p.Earlier c' st') (hr : c'.weight st' < c.weight st) :
    p.Earlier c st := by
  cases p with
  | external | operation => exact Nat.lt_trans h hr
  | stopped stop =>
    cases stop with
    | leaf => trivial
    | choose w kd k =>
      intro b
      apply Prod.lex_def.2 ∘ Or.inl
      have hb := Prod.lex_def.1 (h b)
      change (k b).1.weight (k b).2 < c.weight st
      rcases hb with hb | ⟨eq, _⟩
      · exact Nat.lt_trans hb hr
      · exact Nat.lt_of_le_of_lt (Nat.le_of_eq eq) hr

variable {N : Type} [DecidableEq N] {unit : N → Nat} [DecidableEq d.Ty] [DialectCall d]
  [DialectDenote d (StateT (Memories N unit) (ChoiceTree ε))]

set_option maxHeartbeats 800000 in
theorem pauseWith_earlier (select : d.Op → Bool) (M : Module d) (fin : List (DVal d) → Nat → Memories N unit → R)
    (c : Cur d ε (Memories N unit)) (st : List (Wait d)) :
    (pauseWith select M fin c st).Earlier c st := by
  fun_induction pauseWith select M fin c st <;> first
    | trivial
    | apply Pause.Earlier.step (by assumption); simp only [Cur.weight, Cur.rank, List.length_cons]; omega
    | intro b; exact Prod.Lex.right _ (treeSize_lt _ b)
    | simp only [Pause.Earlier, Cur.weight, Cur.rank]; omega

theorem pause_earlier (M : Module d) (fin : List (DVal d) → Nat → Memories N unit → R)
    (c : Cur d ε (Memories N unit)) (st : List (Wait d)) :
    (pause M fin c st).Earlier c st := pauseWith_earlier (fun _ => false) M fin c st

end KoanRef.Machine
