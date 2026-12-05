import KoanRef.RunModes

namespace KoanRef.Machine

open Koan Memory

variable {d : Dialect} [TyDenote d.Ty] [DialectSignature d] {ε σ R : Type}

/-- The op's remaining internal choice tree breaks ties between states of
one instruction. Fuel and the instruction's phase order all other steps. -/
def Cur.order (c : Cur d ε σ) : Nat × Nat :=
  (c.rank, match c with
    | .den _ _ _ _ _ t | .ex _ _ _ _ _ t | .pk _ _ _ _ _ _ t | .tpk _ _ _ t => treeSize t
    | _ => 0)

/-- Every suspended continuation is smaller than the state from which the
machine reached the event or internal bit choice. -/
def Pause.Earlier {select : d.Op → Bool} (p : Pause d ε σ R select) (c : Cur d ε σ) : Prop := match p with
  | .operation n .. => 4 * n + 4 < c.rank
  | .external fr _ _ _ => 4 * fr.n + 1 < c.rank
  | .stopped (.choose _ _ k) => ∀ b, Prod.Lex (· < ·) (· < ·) (k b).1.order c.order
  | .stopped (.leaf _) => True

/-- An instruction that decreased the primary fuel/phase rank preserves
that bound regardless of the next operation's tree. -/
theorem Pause.Earlier.step {select : d.Op → Bool} {p : Pause d ε σ R select} {c c' : Cur d ε σ} (h : p.Earlier c')
    (hr : c'.rank < c.rank) : p.Earlier c := by
  cases p with
  | external | operation => exact Nat.lt_trans h hr
  | stopped stop =>
    cases stop with
    | leaf => trivial
    | choose w kd k =>
      intro b
      apply Prod.lex_def.2 ∘ Or.inl
      have hb := Prod.lex_def.1 (h b)
      change (k b).1.rank < c.rank
      rcases hb with hb | ⟨eq, _⟩
      · exact Nat.lt_trans hb hr
      · exact Nat.lt_of_le_of_lt (Nat.le_of_eq eq) hr

variable {N : Type} [DecidableEq N] {unit : N → Nat} [DecidableEq d.Ty] [DialectCall d]
  [DialectDenote d (StateT (Memories N unit) (ChoiceTree ε))]

set_option maxHeartbeats 800000 in
theorem pauseWith_earlier (select : d.Op → Bool) (M : Module d) (fin : List (DVal d) → Nat → Memories N unit → R)
    (c : Cur d ε (Memories N unit)) (st : List (Frame d)) :
    (pauseWith select M fin c st).Earlier c := by
  fun_induction pauseWith select M fin c st <;> first
    | trivial
    | apply Pause.Earlier.step (by assumption); simp only [Cur.rank]; omega
    | intro b; exact Prod.Lex.right _ (treeSize_lt _ b)
    | simp only [Pause.Earlier, Cur.rank]; omega

theorem pause_earlier (M : Module d) (fin : List (DVal d) → Nat → Memories N unit → R)
    (c : Cur d ε (Memories N unit)) (st : List (Frame d)) :
    (pause M fin c st).Earlier c := pauseWith_earlier (fun _ => false) M fin c st

end KoanRef.Machine
