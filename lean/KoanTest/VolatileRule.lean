import Koan.Core.VolatileLaws

/-! Running volatile loads and stores against a fixed world. -/

namespace KoanTest.VolatileRule

open Koan Koan.Core Koan.Memory

private abbrev layout (_ : Nat) : MemLayout := .default
private abbrev State := TraceState Nat (unitsOf layout)
private abbrev byte (n : BitVec 8) : DVal CoreDialect := ⟨.int 8, .value n⟩
private abbrev ptr (i : Nat) (o : Int := 0) : Pointer := ⟨some i, o⟩

private def start : State :=
  ⟨Memories.empty.set 0 ⟨[
    ⟨.stack, 8, List.replicate 8 (.bits 3), true, none, false⟩,
    ⟨.global, 8, List.replicate 8 (.bits 4), true, none, true⟩,
    ⟨.heap, 8, List.replicate 8 .poison, false, none, false⟩]⟩, [(0, 1)]⟩

private def load (t : Ty) (p : PoisonOr Pointer) (a : Option Nat := none) :=
  volatileLoadStep layout id 0 t a p start

private def store (v : DVal CoreDialect) (p : PoisonOr Pointer) (a : Option Nat := none) :=
  volatileStoreStep layout id 0 v a p start

-- At the private byte holding 3, the world supplies 7. The access leaves
-- its state intact and shows exactly one request with the observed value.
#guard match (load (.int 8) (.value (ptr 0))).atAnswer (some ([byte 7], [])) with
  | some (.ok (.cons x .nil, [⟨.volatileLoad 0 .poison (.int 8), ([⟨.int 8, y⟩], [])⟩], s)) =>
    BEq.beq (α := PoisonOr (BitVec 8)) x (.value 7) && BEq.beq (α := PoisonOr (BitVec 8)) y (.value 7) && s.escaped == start.escaped &&
      (s.mem.load 0 (ptr 0) 1 1).toOption == some [.bits 3]
  | _ => false

-- World handle zero denotes local allocation one. A handle of the wrong
-- memory or an unknown handle is refused.
#guard match (load (.ptr 0) (.value (ptr 0))).atAnswer (some ([⟨.ptr 0, .value (ptr 0 2)⟩], [])) with
  | some (.ok (.cons p .nil, [⟨.volatileLoad 0 .poison (.ptr 0), ([⟨.ptr 0, w⟩], [])⟩], _)) =>
    BEq.beq (α := PoisonOr Pointer) p (.value (ptr 1 2)) && BEq.beq (α := PoisonOr Pointer) w (.value (ptr 0 2))
  | _ => false

#guard ((load (.ptr 1) (.value (ptr 0))).atAnswer (some ([⟨.ptr 1, .value (ptr 0)⟩], []))).isNone
#guard ((load (.ptr 0) (.value (ptr 0))).atAnswer (some ([⟨.ptr 0, .value (ptr 3)⟩], []))).isNone

-- The answer must have the right type and arity. Only a store takes an
-- empty reply. A missing answer or a memory action does not fit.
#guard ((load (.int 8) (.value (ptr 0))).atAnswer none).isNone
#guard ((load (.int 8) (.value (ptr 0))).atAnswer (some ([], []))).isNone
#guard ((load (.int 8) (.value (ptr 0))).atAnswer (some ([byte 1, byte 2], []))).isNone
#guard ((load (.int 8) (.value (ptr 0))).atAnswer (some ([⟨.int 16, .value 7⟩], []))).isNone
#guard ((load (.int 8) (.value (ptr 0))).atAnswer (some ([byte 7], [.free 0]))).isNone
#guard ((store (byte 6) (.value (ptr 0))).atAnswer (some ([byte 6], []))).isNone
#guard ((store (byte 6) (.value (ptr 0))).atAnswer (some ([], [.free 0]))).isNone

-- Faults happen before an event, even with no script.
private def fault {α} (step : VolatileStep State α) : Option String :=
  match step.atAnswer none with
  | some (.error (reason, [])) => some reason
  | _ => none

#guard fault (load (.int 8) .poison) == some poisonPointer
#guard fault (store (byte 5) .poison) == some poisonStorePointer
#guard fault (load (.int 16) (.value (ptr 0 1))) == some Fault.misaligned.reason
#guard fault (load (.int 8) (.value (ptr 0 8))) == some Fault.outOfBounds.reason
#guard fault (load (.int 8) (.value (ptr 2))) == some Fault.freed.reason
#guard fault (store (byte 6) (.value (ptr 1))) == some Fault.constant.reason

-- A float store updates little-endian bytes and shows its original typed value.
#guard match (store ⟨.float 5 10, .value 0x7e01⟩ (.value (ptr 0 2))).atAnswer (some ([], [])) with
  | some (.ok (_, [⟨.volatileStore 0 .poison ⟨.float 5 10, v⟩, ([], [])⟩], s)) =>
    BEq.beq (α := PoisonOr (BitVec 16)) v (.value 0x7e01) &&
      (s.mem.load 0 (ptr 0 2) 2 2).toOption == some [.bits 1, .bits 0x7e] && s.escaped == start.escaped
  | _ => false

-- A pointer stored to its own address escapes. The event shows that handle
-- in both fields and the store writes pointer fragments using the local id.
#guard match (store ⟨.ptr 0, .value (ptr 0)⟩ (.value (ptr 0))).atAnswer (some ([], [])) with
  | some (.ok (_, [⟨.volatileStore 0 loc ⟨.ptr 0, v⟩, ([], [])⟩], s)) =>
    loc == .value (ptr 1) && BEq.beq (α := PoisonOr Pointer) v (.value (ptr 1)) &&
      s.escaped == [(0, 1), (0, 0)] && (s.mem.load 0 (ptr 0) 1 1).toOption == some [.frag 0 (ptr 0) 0]
  | _ => false

end KoanTest.VolatileRule
