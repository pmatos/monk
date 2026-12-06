import Koan.Core.AsmConsume

/-! Actions in a mixed script use a single ordered cursor. Keyed answers
are independent of both that cursor and first-occurrence order. -/

namespace KoanTest.AsmScript
open Koan Koan.Core Koan.Memory

private abbrev width (_ : Nat) := 8
private def mem : TraceState Nat width := TraceState.init Memories.empty
private def block (s : String) (observable := false) : AsmBlock :=
  ⟨"host", s, "", [], .explicit (if observable then [.observable] else [])⟩
private def byte (v : BitVec 8) : DVal CoreDialect := ⟨.int 8, .value v⟩
private def entry (s : String) (v : BitVec 8) : AsmEntry Nat :=
  (asmKey id (block s) [.int 8] [] mem, .returned ⟨[⟨.int 8, .value v⟩], []⟩)

private def table := AsmOracle.ofTable [entry "A" 7, entry "B" 9]
private abbrev Act_ := Act AsmRequest AsmTraceAnswer
private abbrev Cursor := Script.State Act_ (TraceState Nat width) (BitVec 8)

private def read (s : String) (visible : Bool) (state : Cursor) :=
  consumeAsm id id (fun _ v => .ok (.returned ([byte v], []))) table (block s visible) [.int 8] [] state

private def resultByte : Except Script.Fault (List (DVal CoreDialect)) → Option Nat
  | .ok [⟨.int _, .value v⟩] => some v.toNat
  | _ => none

private def runSeq (ops : List (String × Bool)) :
    Option (List Nat × List (BitVec 8) × List String) := do
  let mut cursor : Cursor := ⟨mem, [19, 23], []⟩
  let mut values := []
  for (s, observable) in ops do
    let (result, after) := read s observable cursor
    values := values ++ [← resultByte result]
    cursor := after
  return (values, cursor.remaining, cursor.revActs.reverse.map (·.event.block.template))

#guard runSeq [("A", false), ("io", true), ("B", false), ("A", false), ("io", true)] ==
  some ([7, 19, 9, 7, 23], [], ["io", "io"])
#guard runSeq [("B", false), ("A", false)] == some ([9, 7], [19, 23], [])
#guard runSeq [("unknown", false)] == none
#guard (insertAsmEntry [entry "A" 7] (entry "A" 8)).isOk == false

end KoanTest.AsmScript
