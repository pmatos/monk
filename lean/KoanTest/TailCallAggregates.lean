import Koan.Core.TailCallRule

/-!
Tests of the System V classes that the rule of a proper tail call gives an
aggregate passed by value (#53, `Koan.Core.TailCallAggregates`), each the
classes that `tests/mojo/test_x86_64_abi_aggregate.mojo` pins for the
backend, as `tests/mojo/test_tail_call_places.mojo` checks for monk's
validator, and of where the placement puts aggregates among other
arguments.
-/

namespace KoanTest.TailCallAggregates

open Koan Koan.Core

/-- The core's own view. -/
abbrev core : DialectView CoreDialect CoreDialect := DialectView.id CoreDialect

/-- Memory 0 of bytes, and memory 1 of 16-bit units. -/
def lay (n : Nat) : MemLayout :=
  if n = 1 then { mem := 1, unit := 16, pointer := 64, order := .little } else .default

/-- A layout of memory 0 with the fields `fs`. -/
def agg (size align : Nat) (fs : List (Field CoreDialect)) (mem : Nat := 0) :
    Aggregate CoreDialect :=
  ⟨"a", mem, size, align, fs⟩

/-- The classes of an argument that passes in registers. -/
def inRegs (size align : Nat) (ws : List Word) : Option ByValue := some ⟨false, ws, size, align⟩

/-- `struct { float f; int i; }` shares one INTEGER eightbyte. -/
example : classify core lay (agg 8 4 [⟨0, .float 8 23, none⟩, ⟨4, .int 32, none⟩]) false =
    inRegs 8 4 [.integer] := by decide

/-- `struct { double d; long l; }` takes an SSE and an INTEGER eightbyte. -/
example : classify core lay (agg 16 8 [⟨0, .float 11 52, none⟩, ⟨8, .int 64, none⟩]) false =
    inRegs 16 8 [.sse, .integer] := by decide

/-- `struct { long a, b, c; }` passes in memory. -/
example : classify core lay (agg 24 8 [⟨0, .int 64, some 3⟩]) false =
    some ⟨true, [], 24, 8⟩ := by decide

/-- `struct { float a; short s; float b; }`: a short makes its eightbyte
INTEGER. -/
example : classify core lay
    (agg 12 4 [⟨0, .float 8 23, none⟩, ⟨4, .int 16, none⟩, ⟨8, .float 8 23, none⟩]) false =
    inRegs 12 4 [.integer, .sse] := by decide

/-- `struct { __float128 q; }` takes one whole SSE register. -/
example : classify core lay (agg 16 16 [⟨0, .float 15 112, none⟩]) false =
    inRegs 16 16 [.sse, .sseUp] := by decide

/-- `struct { long double x; }` passes in memory, and comes back in
`%st0`. -/
example : classify core lay (agg 16 16 [⟨0, .float 15 64, none⟩]) false =
      some ⟨true, [], 16, 16⟩ ∧
    classify core lay (agg 16 16 [⟨0, .float 15 64, none⟩]) true =
      inRegs 16 16 [.x87, .x87Up] := by decide

/-- `struct { _Alignas(16) long a; }` leaves its second eightbyte with no
class; a layout of size 0 passes nothing. -/
example : classify core lay (agg 16 16 [⟨0, .int 64, none⟩]) false =
      inRegs 16 16 [.integer, .noClass] ∧
    classify core lay (agg 0 1 []) false = inRegs 0 1 [] := by decide

/-- `i24` elements are integers, and a float format that C lacks is too. -/
example : classify core lay (agg 16 4 [⟨0, .int 24, some 4⟩]) false =
      inRegs 16 4 [.integer, .integer] ∧
    classify core lay (agg 2 1 [⟨0, .float 4 3, some 2⟩]) false = inRegs 2 1 [.integer] := by
  decide

/-- A layout of 16-bit units cannot be classified. -/
example : classify core lay (agg 2 1 [⟨0, .int 16, none⟩] 1) false = none := by decide

/-- After five integers, a pair of INTEGER eightbytes no longer fits the
registers and takes 16 stack bytes, and a float after it still takes an
SSE register. -/
example : passedBytes false ((List.replicate 5 (.value (.int 64))) ++
    [.byValue ⟨false, [.integer, .integer], 16, 8⟩, .value (.float 11 52)]) = 16 := by decide

/-- A layout of 32 bytes aligned to 32 after one stack eightbyte starts at
32 and pads the area to 64. -/
example : passedBytes false ((List.replicate 7 (.value (.int 64))) ++
    [.byValue ⟨true, [], 32, 32⟩]) = 64 := by decide

end KoanTest.TailCallAggregates
