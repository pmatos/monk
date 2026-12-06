import KoanRef.Machine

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

theorem kont_error : ∀ (st : List (Frame d)) (e : Stuck) (S : Memories N unit),
    endWith fin <$> kont (ε := ε) M st (.pure (.error e, S)) = .pure (.error e)
  | [], _, _ => rfl
  | _ :: st, e, S => kont_error st e S.exit

theorem kont_fuel : ∀ (st : List (Frame d)) (S : Memories N unit),
    endWith fin <$> kont (ε := ε) M st (.pure (.ok .fuelExhausted, S)) = .pure (.ok .fuelExhausted)
  | [], _ => rfl
  | _ :: st, S => kont_fuel st S.exit

theorem kont_ub (r : String) : ∀ st : List (Frame d),
    kont (ε := ε) (N := N) (unit := unit) M st (.ub r) = .ub r
  | [] => rfl
  | _ :: st => kont_ub r st

theorem kont_noOutcome (e : ε) : ∀ st : List (Frame d),
    kont (N := N) (unit := unit) M st (.noOutcome e) = .noOutcome e
  | [] => rfl
  | _ :: st => kont_noOutcome e st

theorem kont_choose (w : Nat) (c : ChoiceKind) : ∀ (st : List (Frame d))
    (k : BitVec w → Paths d ε (Memories N unit)),
    kont M st (.choose w c k) = .choose w c fun b => kont M st (k b)
  | [], _ => rfl
  | _ :: st, _ => kont_choose w c st _

/-- The callers of a tail call's callee go on as they would from the paths
of its run in a frame of its own: each first leaves the frame it returns
from, and leaving a frame after an empty one is entered is leaving it. A
tail call pushes no frame (ADR-2026-11-09-1553). -/
theorem kont_tail : ∀ (st : List (Frame d)) (x : Paths d ε (Memories N unit)),
    kont M st (x.bind fun p => .pure (p.1, p.2.exit.enter)) = kont M st x
  | [], x => by
    show ChoiceTree.bind _ _ = ChoiceTree.bind _ _
    rw [ChoiceTree.bind_assoc]
    rfl
  | fr :: st, x => by
    show kont M st _ = kont M st _
    rw [ChoiceTree.bind_assoc]
    rfl

end Proofs

end KoanRef.Machine
