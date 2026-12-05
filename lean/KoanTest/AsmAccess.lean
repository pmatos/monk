import Koan.Core.AsmRenaming
import Koan.Core.AsmFinite
import Koan.Core.MemoryRuns
import Koan.Core.TextLaws
import KoanRef.Utf8

/-! A private object in front of the target's allocations changes program
IDs. The matching key and response retain the exact typed operand, written
destination, pointer fragment and relative fresh allocation. -/

namespace KoanTest.AsmAccess

open Koan Koan.Core Koan.Memory

private def shift : Renaming Nat := fun _ a => some (a + 1)
private def b : AsmBlock := ⟨"host", "move", "", [], .explicit [.reads (.these [0]), .writes (.these [0])]⟩
private def operand (a : Nat) : DVal CoreDialect := ⟨.ptr 0, (.value ⟨some a, -4⟩ : PoisonOr Pointer)⟩
private def snapshot (a : Nat) : AsmRead Nat := ⟨0, a, [.frag 0 (some (a + 3)) (-4) 1]⟩
private def key (a : Nat) : AsmKey Nat := ⟨b, [.ptr 0], [operand a], [snapshot a]⟩
private def response (a : Nat) : AsmAnswer :=
  ⟨[⟨.ptr 0, (.value (some (.fresh 0), 0) : PoisonOr (Option AsmRef × Int))⟩],
    [.alloc 0 2 0, .store (.existing 0 a) 0 [.frag 0 (some (.existing 0 (a + 3))) (-4) 1]]⟩

example : shift.Injective := fun _ _ _ _ ha hb => Nat.succ.inj (Option.some.inj (ha.trans hb.symm))
example : (key 3).Under id shift (key 4) := ⟨key 4, rfl, rfl, rfl, rfl, List.Perm.refl _⟩
example : (response 3).rename id shift = some (response 4) := rfl
example : AsmHandlesUnder shift [(0, 3), (0, 6)] [(0, 4), (0, 7)] := rfl
example : ¬ AsmHandlesUnder shift [(0, 3), (0, 6)] [(0, 7), (0, 4)] := by unfold AsmHandlesUnder shift; decide
example : (key 3).rename id (fun _ _ => none) = none := rfl

private def unit (_ : Nat) := 8
private def bytes (u : MemUnit 8) : Memories Nat unit :=
  Memories.empty.set 0 ⟨[⟨.stack, 1, [u], true, none, false⟩]⟩
private def initial (u : MemUnit 8) : TraceState Nat unit := ⟨bytes u, [(0, 0)]⟩
private def writes : AsmBlock := ⟨"host", "write", "", [], .explicit [.writes (.these [0]), .observable]⟩

private theorem states : initial .poison ⊑ initial (.bits 7) := by
  refine ⟨⟨rfl, fun x => ?_, rfl⟩, rfl⟩
  by_cases zero : x = 0
  · subst x
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨trivial, trivial⟩⟩, trivial⟩
  · simpa [initial, bytes, Memories.set_mem_ne, Ne.symm zero] using
      Memory.isRefinedBy_refl ((Memories.empty (Mem := Nat) (unit := unit)).mem x)

private theorem views (u : MemUnit 8) :
    asmView id writes.decl.effects.reads (initial u) [] = initial u := by
  unfold asmView
  rw [asmReach.eq_def, dite_eq_left (by change 0 < 1; decide)]
  change asmReach id _ (initial u) 1 = initial u
  rw [asmReach.eq_def, dite_eq_right (by change ¬ 1 < 1; decide)]

private theorem access : AsmAccessAgrees id writes [] [] (initial .poison) (initial (.bits 7)) where
  state := states
  handles := by rw [views, views]; rfl
  request := fun _ => by rw [views, views]; rfl
  key := by decide

/-- The different unread byte remains private to the operation, and its
write capability is shared. Every permitted answer replays from the
source, even when it writes over that byte or deliberately faults. -/
example (world : AsmOracle Nat) {out}
    (target : traceAsm id world writes [] [] (initial (.bits 7)) out) :
    AsmPathRefined (traceAsm id world writes [] []) (initial .poison) out :=
  traceAsm_matched id world writes [] [] access target

private def program := "target \"host\"\n\nfunc @quiet() {\n^e:\n  ret @0\n}\n\nfunc @io() {\n^e:\n  asm \"host\" \"io\" \"\" clobbers() effects(observable) @0\n  ret @0\n}\n\nfunc @middle() {\n^e:\n  call @io @0\n  ret @0\n}\n\nfunc @via() {\n^e:\n  call @middle @0\n  ret @0\n}\n\nfunc @pick(%p: ptr) {\n^e:\n  call_indirect params() results() %p @0\n  ret @0\n}\n\nlocs {\n  @0 = unknown\n}\n"

private def reaches (names : List Name) : Option (List Bool) := do
  let m ← (KoanRef.parseBytes (d := CoreDialect) program.toUTF8).toOption
  names.mapM fun name => reachesAssembly m.table <$> m.func? name

#guard reaches ["quiet", "io", "middle", "via"] == some [false, true, true, true]

-- An indirect call may select any function of the table, `@io` included.
#guard reaches ["pick"] == some [true]

end KoanTest.AsmAccess
