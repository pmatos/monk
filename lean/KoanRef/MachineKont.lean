import KoanRef.MachineDenote

/-!
# The callers' rest of a run that ends, chooses or tail-calls

What `kont`, the spec's tree of the callers that wait, gives when the
function that runs ends, chooses, or tail-calls (ADR-2026-11-09-1553).
`Machine.advance_tree` (`KoanRef.MachineTree`) builds on these.
-/

namespace KoanRef.Machine

open Koan Memory

variable {d : Dialect} [TyDenote d.Ty] [DialectSignature d] {ε : Type} {N : Type}
  [DecidableEq N] {unit : N → Nat} [DecidableEq d.Ty] [DialectCall d]
  [DialectDenote d (StateT (Memories N unit) (ChoiceTree ε))] {R : Type}

section Proofs

variable (M : Module d) (fin : List (DVal d) → Memories N unit → R)

theorem kont_error : ∀ (st : List (Wait d)) (e : Stuck) (S : Memories N unit),
    endWith fin <$> kont (ε := ε) M st (.pure (.error e, S)) = .pure (.error e)
  | [], _, _ => rfl
  | w :: st, e, S => by
    show endWith fin <$> kont M st ((Wait.cont M w (.error e, S))) = _
    exact kont_error st e S.exit

theorem kont_fuel : ∀ (st : List (Wait d)) (S : Memories N unit),
    endWith fin <$> kont (ε := ε) M st (.pure (.ok .fuelExhausted, S)) = .pure (.ok .fuelExhausted)
  | [], _ => rfl
  | ⟨caller, _, _⟩ :: st, S => by
    show endWith fin <$> kont M st ((Wait.cont M ⟨caller, _, _⟩ (.ok .fuelExhausted, S))) = _
    cases caller <;> exact kont_fuel st S.exit

theorem kont_ub (r : String) : ∀ st : List (Wait d),
    kont (ε := ε) (N := N) (unit := unit) M st (.ub r) = .ub r
  | [] => rfl
  | _ :: st => kont_ub r st

theorem kont_noOutcome (e : ε) : ∀ st : List (Wait d),
    kont (N := N) (unit := unit) M st (.noOutcome e) = .noOutcome e
  | [] => rfl
  | _ :: st => kont_noOutcome e st

theorem kont_choose (w : Nat) (c : ChoiceKind) : ∀ (st : List (Wait d))
    (k : BitVec w → Paths d ε (Memories N unit)),
    kont M st (.choose w c k) = .choose w c fun b => kont M st (k b)
  | [], _ => rfl
  | _ :: st, _ => kont_choose w c st _

end Proofs

end KoanRef.Machine
