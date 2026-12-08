import KoanRef.MachinePause

/-!
# A whole run under one call that is not a tail call

`KoanRef.MachineChain` states the chain of tail calls and
`KoanRef.MachinePause` proves that a pause from a chain state keeps its stack
unless it returns, where `Pause.PopIn` names the return.

This module bounds a whole run: `ChainReaches` follows the machine's actual
steps from a chain state and stops before the first pause that returns. The
stack is not a premise of a step: `chainReaches_stack` derives that every
state that the relation reaches has the stack the run started with, and
`chainReaches_chain` that it runs a chain state. `chainReaches_reaches`
places every such state in the machine's `Reaches`.
-/

namespace KoanRef.Machine

open Koan Memory Bindings

variable {d : Dialect} [TyDenote d.Ty] [DialectSignature d] {ε : Type}
  {N : Type} [DecidableEq N] {u : N → Nat} [DecidableEq d.Ty] [DialectCall d]
  [DialectDenote d (StateT (Memories N u) (ChoiceTree ε))] {R : Type}

omit [DecidableEq N] in
/-- A stop with no world that is a choice goes on to states that keep the
stack and the chain. -/
theorem Pause.KeepsChain.advance {M : Module d} {P : Func d → Prop} {st : List (Frame d)}
    {p : Pause d ε (Memories N u) R (fun _ => false)}
    (hk : p.KeepsChain M P st)
    {w : Nat} {kd : ChoiceKind} {k : BitVec w → Cur d ε (Memories N u) × List (Frame d)}
    (hadv : p.withoutWorld = .choose w kd k) :
    ∀ b, (k b).2 = st ∧ (k b).1.ChainState (N := N) (u := u) (ε := ε) M P := by
  cases p with
  | stopped stop =>
    cases stop with
    | leaf => cases hadv
    | choose w' kd' k' => cases hadv; exact hk
  | external => cases hadv
  | operation n f env o os args state stack hsel => simp at hsel

/-- A run of a chain of tail calls, up to the first pause that returns: each
step is an actual `advance` step of the machine, taken from a chain state,
whose pause does not return (`¬ Pause.PopIn`). The relation's premises do not
mention the stack that results. -/
inductive ChainReaches (M : Module d) (P : Func d → Prop)
    (fin : List (DVal d) → Memories N u → R) :
    Cur d ε (Memories N u) × List (Frame d) → Cur d ε (Memories N u) × List (Frame d) → Prop
  | refl {c : Cur d ε (Memories N u)} {st : List (Frame d)}
      (hc : c.ChainState (N := N) (u := u) (ε := ε) M P) :
      ChainReaches M P fin (c, st) (c, st)
  | choose (p q : Cur d ε (Memories N u) × List (Frame d)) {w : Nat} {kd : ChoiceKind}
      {k : BitVec w → Cur d ε (Memories N u) × List (Frame d)} (b : BitVec w) :
      ChainReaches M P fin p q →
      q.1.ChainState (N := N) (u := u) (ε := ε) M P →
      advance (N := N) (unit := u) (ε := ε) M fin q.1 q.2 = .choose w kd k →
      ¬ Pause.PopIn (fun _ => false) M q.1 q.2 →
      ChainReaches M P fin p (k b)

/-- Every state that the relation reaches before the chain returns keeps the
stack that the run started with. -/
theorem chainReaches_stack {M : Module d} {P : Func d → Prop} (hM : Module.TailChain M P)
    (hpick : PickClosed (N := N) (u := u) (ε := ε) M P)
    {fin : List (DVal d) → Memories N u → R}
    {p q : Cur d ε (Memories N u) × List (Frame d)}
    (h : ChainReaches M P fin p q) : q.2 = p.2 := by
  induction h with
  | refl => rfl
  | choose p q b _ hchain hadv hnopop ih =>
      rcases pauseWith_keepsChain hM hpick (fun _ => false) (fun vs _ S => fin vs S)
        q.1 q.2 hchain with hk | hp
      · exact ((Pause.KeepsChain.advance hk hadv b).1).trans ih
      · exact absurd hp hnopop

/-- Every state that the relation reaches before the chain returns runs a
chain state. -/
theorem chainReaches_chain {M : Module d} {P : Func d → Prop} (hM : Module.TailChain M P)
    (hpick : PickClosed (N := N) (u := u) (ε := ε) M P)
    {fin : List (DVal d) → Memories N u → R}
    {p q : Cur d ε (Memories N u) × List (Frame d)}
    (h : ChainReaches M P fin p q) :
    q.1.ChainState (N := N) (u := u) (ε := ε) M P := by
  induction h with
  | refl hc => exact hc
  | choose p q b _ hchain hadv hnopop ih =>
      rcases pauseWith_keepsChain hM hpick (fun _ => false) (fun vs _ S => fin vs S)
        q.1 q.2 hchain with hk | hp
      · exact (Pause.KeepsChain.advance hk hadv b).2
      · exact absurd hp hnopop

/-- Every state that the relation reaches before the chain returns is a
state that `Reaches` reaches. -/
theorem chainReaches_reaches {M : Module d} {P : Func d → Prop}
    {fin : List (DVal d) → Memories N u → R}
    {p q : Cur d ε (Memories N u) × List (Frame d)}
    (h : ChainReaches M P fin p q) :
    Reaches (N := N) (unit := u) (ε := ε) M fin p q := by
  induction h with
  | refl => exact Reaches.refl _
  | choose _ _ b _ _ hadv _ ih => exact Reaches.choose b ih hadv

end KoanRef.Machine
