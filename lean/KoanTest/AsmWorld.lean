import Koan.Core.AsmNoWorld

/-! The two views of assembly: public handles for observable blocks and
allocation identities for repeated unobservable answers. -/

namespace KoanTest.Asm

open Koan Koan.Core Koan.Memory

private abbrev width (_ : Nat) := 8

private def memory : TraceState Nat width :=
  ⟨(Memories.empty.set 0 ⟨[⟨.stack, 1, [.frag 0 ⟨some 1, 0⟩ 0], true, none, false⟩,
      ⟨.stack, 1, [.bits 7], true, none, false⟩,
      ⟨.stack, 1, [.bits 99], true, none, false⟩]⟩).set 1
      ⟨[⟨.heap, 1, [.bits 17], true, none, false⟩]⟩, [(1, 0)]⟩

private def pointer : DVal CoreDialect := ⟨.ptr 0, .value ⟨some 0, 0⟩⟩
private def byte (v : BitVec 8) : DVal CoreDialect := ⟨.int 8, .value v⟩
private def block (terms : List AsmEffect) : AsmBlock := ⟨"host", "block", "", [], .explicit terms⟩
private def view (s : TraceState Nat width) :=
  asmView id .every s [pointer]

-- Both the pointer operand and its pointee are visible. A private sibling
-- allocation and an escaped allocation in an unread memory are absent.
#guard (view memory).escaped == [(1, 0), (0, 0), (0, 1)]
#guard (asmRequest id (block [.reads (.these [0])]) [] [pointer] (view memory)).handles == [1, 2]
#guard (asmRequest id (block [.reads (.these [0])]) [] [pointer] (view memory)).seen ==
  [[.frag 0 (some 2) 0 0], [.bits 7]]
#guard (asmKey id (block []) [.ptr 0] [pointer] (view memory)).reads.isEmpty

private def changed (id_ : Nat) : TraceState Nat width :=
  {memory with mem := (memory.mem.store 0 ⟨some id_, 0⟩ [.bits 8] 1).toOption.getD memory.mem}

private def keyReads (s : TraceState Nat width) :=
  (asmKey id (block [.reads (.these [0])]) [] [pointer] (view s)).reads

#guard keyReads memory != keyReads (changed 1)
#guard keyReads memory == keyReads (changed 2)

private def call (s : TraceState Nat width) (ops : List AsmEffect) (actions : List WorldAct) :=
  answerAsm id (block ops) [] [pointer] s (asmView id (block ops).decl.effects.reads s [pointer]) ([], actions)

#guard (call memory [.writes (.these [0])] [.store 1 0 [.bits 9]]).isSome
#guard (call memory [.writes (.these [0])] [.store 2 0 [.bits 9]]).isNone
#guard (call memory [.reads (.these [0]), .writes (.these [0])] [.store 2 0 [.bits 9]]).isSome
#guard (call memory [.writes (.these [0])] [.store 0 0 [.bits 9]]).isNone
#guard (call memory [] [.alloc 0 1 0]).isNone
#guard (call memory [.allocates (.these [0])] [.free 0]).isNone
#guard (call memory [.reads .every] []).map (·.2.escaped) == some [(1, 0)]
#guard (call memory [.writes .every] []).map (·.2.escaped) == some [(1, 0), (0, 0)]

private def returnPtr : AsmAnswer := ⟨[⟨.ptr 0, .value (some (.existing 0 0), 0)⟩], []⟩
private def resultPtr (s : TraceState Nat width) : Option Pointer := do
  let (⟨.ptr _, .value p⟩ :: _, _) ←
    answerPureAsm id (block []) [.ptr 0] [pointer] s (view s) returnPtr | none
  return p

-- Granting another allocation an external handle cannot change the program
-- pointer returned by the same keyed answer.
#guard resultPtr memory == some ⟨some 0, 0⟩
#guard resultPtr { memory with escaped := [(1, 0), (0, 2)] } == some ⟨some 0, 0⟩

private def createPtr : AsmAnswer :=
  ⟨[⟨.ptr 0, .value (some (.fresh 0), 0)⟩], [.alloc 0 1 0]⟩

#guard (answerPureAsm id (block [.allocates (.these [0])]) [.ptr 0] [] memory memory createPtr).isSome
#guard (answerPureAsm id (block [.allocates (.these [1])]) [.ptr 0] [] memory memory createPtr).isNone

-- A pointer behind an unread memory cannot be discovered and written through.
#guard (asmView id (.these [1]) memory [pointer]).escaped == [(1, 0), (0, 0)]
#guard (asmView id (.these [0]) memory [pointer]).escaped == (view memory).escaped

-- A new world allocation can make an operand escape within the same answer.
#guard (call memory [.writes (.these [0]), .allocates (.these [0])]
  [.alloc 0 1 0, .store 2 0 [.frag 0 (some 1) 0 0]]).map (·.2.escaped) ==
    some [(1, 0), (0, 0), (0, 3)]

private def replyByte (v : BitVec 8) : AsmAnswer := ⟨[⟨.int 8, .value v⟩], []⟩

private def fixed (a : AsmResponse AsmAnswer) : AsmOracle Nat :=
  ⟨fun _ => some a, fun _ => rfl⟩

-- Every scalar byte is a possible result of the same block without a world.
example (v : BitVec 8) :
    asmNoWorldValues (fun oracle => traceAsm id oracle (block []) [.int 8] []) memory (.ok [byte v]) := by
  refine ⟨memory, fixed (.returned (replyByte v)), [], [byte v], memory, ?_, rfl⟩
  let env := asmView id (block []).decl.effects.reads memory []
  change some ([byte v], {env with escaped := memory.escaped ++ env.escaped.drop env.escaped.length}) =
    some ([byte v], memory)
  simp only [List.drop_length, List.append_nil]
  congr 2
  rw [show env.mem = memory.mem from asmView_mem id _ memory []]

-- No may_ub means the same keyed world cannot make the block UB.
example (r : String) : ¬ traceAsm id (fixed (.ub r)) (block []) [] [] memory (.error (r, [])) := by
  intro h
  exact Bool.noConfusion h.1

-- An observable operation may fault after the world sees it only with may_ub.
example (r : String) :
    let b := block [.observable, .mayUB]
    let ev := asmRequest id b [] [] (asmView id b.decl.effects.reads memory [])
    traceAsm id (fixed (.ub "unused")) b [] [] memory (.error (r, [⟨ev, .ub r⟩])) :=
  .inr ⟨r, rfl, rfl⟩

example (r : String) (acts) :
    ¬ traceAsm id (fixed (.ub "unused")) (block [.observable]) [] [] memory (.error (r, acts)) := by
  rintro (⟨_, _, _, _, h⟩ | ⟨_, h, _⟩)
  · cases h
  · cases h

-- A defined input can produce a poison result exactly where may_poison permits it.
private def poisonResult : Reply := [⟨.int 8, .poison⟩]
#guard (answerAsm id (block []) [.int 8] [] memory memory (poisonResult, [])).isNone
#guard (answerAsm id (block [.mayPoison]) [.int 8] [] memory memory (poisonResult, [])).isSome
#guard (answerAsm id (block []) [.int 8] poisonResult memory memory (poisonResult, [])).isSome
#guard (answerAsm id (block [.mayPoison]) [.int 8] poisonResult memory memory ([byte 1], [])).isNone

end KoanTest.Asm
