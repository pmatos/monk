import Koan

/-!
Tests of the core's events (#51, stage 3a): what the world sees of values
and of escaped memory, how one event refines another, and that the sum of
the core and `gpu` shows the core's events.
-/

namespace KoanTest.CoreEvent

open Koan Koan.Memory Koan.Core

/-- Memories whose units are bytes. -/
abbrev w : Nat → Nat := fun _ => 8

/-- A traced state whose memory 0 holds three allocations: the first, which
holds the byte 5, a fragment of a pointer into itself and one into the
second, escaped with the handle 1; the second, live, which has not escaped;
and the third, freed, which escaped first, with the handle 0. So the
allocation `0` has the handle `1`. -/
def s : TraceState Nat w :=
  ⟨Memories.empty.set 0 ⟨[⟨.global, 1, [.bits 5, .frag 0 ⟨some 0, 2⟩ 0, .frag 0 ⟨some 1, 0⟩ 0],
      true, none, false⟩,
    ⟨.global, 1, [.bits 6], true, none, false⟩,
    ⟨.heap, 1, [.bits 7], false, none, false⟩]⟩, [(0, 2), (0, 0)]⟩

/-! # What the world sees -/

-- A pointer with no provenance is itself; one into the escaped allocation
-- names it by its handle; one into the allocation that has not escaped, or
-- into the freed one, is poison.
#guard s.worldPtr id 0 ⟨none, 3⟩ == some ⟨none, 3⟩
#guard s.worldPtr id 0 ⟨some 0, 1⟩ == some ⟨some 1, 1⟩
#guard s.worldPtr id 0 ⟨some 1, 0⟩ == none
#guard s.worldPtr id 0 ⟨some 2, 0⟩ == none

-- The world sees no units of the freed allocation, and the units of the
-- escaped live one, a fragment of a pointer into it by its handle and one
-- into an allocation it cannot name as poison.
#guard s.seen id == [[], [.bits 5, .frag 0 (some 1) 2 0, .poison]]

/-- A pointer argument into the escaped allocation is seen with its handle,
not its id. -/
example : s.worldVal id ([⟨.ptr 0, .value ⟨some 0, 1⟩⟩] : List (DVal CoreDialect)) =
    [⟨.ptr 0, .value ⟨some 1, 1⟩⟩] := rfl

/-- A pointer argument into the allocation that has not escaped is seen as
poison. -/
example : s.worldVal id ([⟨.ptr 0, .value ⟨some 1, 0⟩⟩] : List (DVal CoreDialect)) =
    [⟨.ptr 0, .poison⟩] := rfl

/-! # Refinement of events -/

/-- An external call on a poison argument is refined by the same call on a
value, and a poison unit the world sees by a unit of bits. -/
example : Event.call "g" [⟨.int 8, .poison⟩] [[.poison]] ⊑
    Event.call "g" [⟨.int 8, .value 5⟩] [[.bits 5]] :=
  ⟨rfl, ⟨⟨rfl, trivial⟩, trivial⟩, ⟨⟨trivial, trivial⟩, trivial⟩⟩

/-- A call of one symbol is not refined by a call of another. -/
example : ¬ Event.call "g" [] [] ⊑ Event.call "h" [] [] := fun h => nomatch h.1

/-- A call on a value is not refined by the same call on another value. -/
example : ¬ Event.call "g" [⟨.int 8, .value 5⟩] [] ⊑ Event.call "g" [⟨.int 8, .value 6⟩] [] :=
  fun ⟨_, ⟨⟨_, h⟩, _⟩, _⟩ => nomatch h

/-- The event of an external call from `s` on a pointer into the escaped
allocation. -/
example : Event.ofCall id s "g" [⟨.ptr 0, .value ⟨some 0, 1⟩⟩] =
    .call "g" [⟨.ptr 0, .value ⟨some 1, 1⟩⟩] [[], [.bits 5, .frag 0 (some 1) 2 0, .poison]] := by
  simp only [Event.ofCall]
  exact congrArg _ (by decide)

/-! # Volatile acts -/

private abbrev CoreAct := Act Event (Reply × List WorldAct)

/-- The location in the live allocation to which the world has no handle. -/
private def privatePtr : Pointer := ⟨some 1, 0⟩

/-- A volatile load's request contains its type and projected location.
The single value in the world's answer is the value read. -/
example : volatileLoadAct id s 0 privatePtr (.int 8) (.value 7) =
    (⟨.volatileLoad 0 .poison (.int 8), ([⟨.int 8, .value 7⟩], [])⟩ : CoreAct) := rfl

/-- Already-escaped locations use their handles and preserve their offsets. -/
example : Event.ofVolatileLoad id s 0 ⟨some 0, 3⟩ (.int 16) =
    .volatileLoad 0 (.value ⟨some 1, 3⟩) (.int 16) := rfl

/-- A load keeps its memory number even when the location is private. -/
example : ¬ Event.volatileLoad 0 .poison (.int 8) ⊑ Event.volatileLoad 1 .poison (.int 8) :=
  fun h => nomatch h.1

/-- A world that is asked for a byte cannot be asked for a wider load. -/
example : ¬ Event.volatileLoad 0 .poison (.int 8) ⊑ Event.volatileLoad 0 .poison (.int 16) :=
  fun h => nomatch h.2.2

/-- Distinct visible offsets cannot describe the same request. -/
example : ¬ Event.ofVolatileLoad id s 0 ⟨some 0, 3⟩ (.int 8) ⊑
    Event.ofVolatileLoad id s 0 ⟨some 0, 4⟩ (.int 8) := fun h => nomatch h.2.1

/-- A load and a store cannot match even at the same private location. -/
example : ¬ Event.volatileLoad 0 .poison (.int 8) ⊑ Event.volatileStore 0 .poison ⟨.int 8, .poison⟩ :=
  fun h => h

private def storeByte (x : BitVec 8) : CoreAct :=
  (volatileStoreAct id s 0 privatePtr ⟨.int 8, .value x⟩).1

/-- A scalar store to a private location never adds that location to the
escaped list. The event shows the byte and has an empty answer. -/
example : volatileStoreAct id s 0 privatePtr ⟨.int 8, .value 5⟩ =
    (⟨.volatileStore 0 .poison ⟨.int 8, .value 5⟩, ([], [])⟩, s) := rfl

/-- The stored pointer escapes with handle 2. A distinct private
destination stays private even though it holds that pointer. -/
example : let initial : TraceState Nat w :=
    { s with mem := s.mem.set 1 ⟨[⟨.stack, 1, [.bits 0], true, none, false⟩]⟩ }
    let (a, next) := volatileStoreAct id initial 1 ⟨some 0, 0⟩ ⟨.ptr 0, .value privatePtr⟩
    a = ⟨.volatileStore 1 .poison ⟨.ptr 0, .value ⟨some 2, 0⟩⟩, ([], [])⟩ ∧
    next.escaped = [(0, 2), (0, 0), (0, 1)] := ⟨rfl, rfl⟩

/-- When the stored pointer names the destination, handing out that value
also gives the location a handle. Both fields use the same handle. -/
example : (volatileStoreAct id s 0 privatePtr ⟨.ptr 0, .value privatePtr⟩).1.event =
    .volatileStore 0 (.value ⟨some 2, 0⟩) ⟨.ptr 0, .value ⟨some 2, 0⟩⟩ := rfl

/-- Every trace below returns the same observation. Its last private store
is also the same. Missing, duplicating or swapping earlier writes still
changes the judgement. -/
private def returned (last : BitVec 8) (tr : List CoreAct) :
    TOutcome CoreAct (ObservedEnd w id (List (DVal CoreDialect))) :=
  let m := s.mem.mem 0
  let final := { m with blocks := m.blocks.modify 1 fun b => { b with units := [.bits last] } }
  .ret tr ⟨[], s.mem.set 0 final, s.escaped, []⟩

example : ¬ returned 6 [storeByte 5, storeByte 6] ⊑ returned 6 [storeByte 6] :=
  fun h => nomatch List.IsRefinedBy.length_eq h.1

example : ¬ returned 6 [storeByte 5, storeByte 6] ⊑ returned 6 [storeByte 5, storeByte 5, storeByte 6] :=
  fun h => nomatch List.IsRefinedBy.length_eq h.1

example : ¬ returned 7 [storeByte 5, storeByte 6, storeByte 7] ⊑
    returned 7 [storeByte 6, storeByte 5, storeByte 7] := by
  intro h
  have values : (⟨.int 8, .value 5⟩ : DVal CoreDialect) ⊑ (⟨.int 8, .value 6⟩ : DVal CoreDialect) :=
    h.1.1.1.2.2
  obtain ⟨_, hv⟩ := values
  exact (by decide : (5 : BitVec 8) ≠ 6) hv

/-- A load's value is part of the trace through the answer, even when the
program discards it. -/
example : ¬ volatileLoadAct id s 0 privatePtr (.int 8) (.value 5) ⊑
    volatileLoadAct id s 0 privatePtr (.int 8) (.value 6) := fun h => by
  have he := congrArg (fun (r : Reply × List WorldAct) => r.1.head?) h.2
  cases he


/-! # The sum of the core and `gpu` -/

section

variable [Gpu.WorkItem]

/-- The sum shows the core's events, since `gpu` shows none. -/
example : DialectTrace.Event CoreGpu = (Core.Event ⊕ Empty) := rfl

/-- An event of the sum refines itself. -/
example : ∀ ev : DialectTrace.Event CoreGpu, ev ⊑ ev :=
  Gpu.event_isRefinedBy_refl

/-- And the world answers them as it answers the core's. -/
example : DialectTrace.Answer CoreGpu = ((Core.Reply × List WorldAct) ⊕ Unit) := rfl

end

/-! # Axioms -/

/-- info: 'Koan.TraceState.seen_isRefinedBy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Koan.TraceState.seen_isRefinedBy

/-- info: 'Koan.Core.Event.ofCall_isRefinedBy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Koan.Core.Event.ofCall_isRefinedBy

/-- info: 'Koan.Dialect.sum.liftsMem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Koan.Dialect.sum.liftsMem

end KoanTest.CoreEvent
