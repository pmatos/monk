import Koan.Core.AllocaText
import Koan.Memory.Ordering

/-!
How `load` is written. Its attributes are its ordering, a word, and
`align(A)` when it gives an alignment, separated by spaces as every op's
attributes are; its one operand is the pointer it loads through, and its
result type is the integer, pointer or float type it loads:

* `%v: i32 = load nonatomic %p @1` loads an `i32` through `%p`, at the
  natural alignment of `i32` in the memory of `%p`;
* `%v: i8 = load nonatomic align(4) %q @1` loads an `i8` through `%q`, an
  access aligned to 4 units;
* `%r: ptr(1) = load nonatomic %p @1` loads a pointer of memory 1 through
  `%p`: that is `loadPtr`;
* `%f: f32 = load nonatomic %p @1` loads an `f32` through `%p`: that is
  `loadFloat`.

Each ordering is a word: `nonatomic`, and the atomic orderings
`unordered`, `monotonic`, `acquire`, `release`, `acq_rel` and `seq_cst`.
Each decodes; M1's validation accepts only `nonatomic`, so the others are
hooks in the format (ADR-2026-11-09-1542). An alignment decodes when it is
not negative, and validation says which are allowed. The ordering is always
written, so each instance has one spelling. An op with one pointer
operand, of any memory, and one integer, pointer or float result decodes; any
other shape does not. A store writes the same attributes, so the two
read them with one reader.
A volatile scalar access writes one `volatile` immediately after the
ordering and before any explicit alignment. This marker adds no operand
or result. Duplicate markers and a marker after the alignment fail to decode.
-/

namespace Koan.Core

open Memory

/-- The word of an ordering. -/
def _root_.Koan.Memory.Ordering.word : Memory.Ordering → String
  | .nonatomic => "nonatomic"
  | .unordered => "unordered"
  | .monotonic => "monotonic"
  | .acquire => "acquire"
  | .release => "release"
  | .acqRel => "acq_rel"
  | .seqCst => "seq_cst"

/-- The ordering that a word names. -/
def decodeOrdering : String → Option Memory.Ordering
  | "nonatomic" => some .nonatomic
  | "unordered" => some .unordered
  | "monotonic" => some .monotonic
  | "acquire" => some .acquire
  | "release" => some .release
  | "acq_rel" => some .acqRel
  | "seq_cst" => some .seqCst
  | _ => none

/-- Each ordering reads back from its word. -/
theorem decodeOrdering_word (o : Memory.Ordering) : decodeOrdering o.word = some o := by
  cases o <;> rfl

/-- The attributes of `load o w a n`: its ordering, and its alignment when it
gives one. -/
def loadAttrs (o : Memory.Ordering) (a : Option Nat) : List Attr :=
  .word o.word :: a.toList.map fun (a : Nat) => .app "align" [.int a]

/-- Reads the attributes of a load or a store: its ordering and an
alignment. -/
def decodeAccess : List Attr → Option (Memory.Ordering × Option Nat)
  | .word ow :: rest => do
    let o ← decodeOrdering ow
    (decodeAlign rest).map (o, ·)
  | _ => none

/-- At a volatile scalar access, the marker follows the ordering. -/
def volatileAttrs (o : Memory.Ordering) (a : Option Nat) : List Attr :=
  .word o.word :: .word "volatile" :: a.toList.map fun (a : Nat) => .app "align" [.int a]

/-- Reads the marker and then uses the ordinary access's ordering and alignment reader. -/
def decodeVolatileAccess : List Attr → Option (Memory.Ordering × Option Nat)
  | .word o :: .word "volatile" :: rest => decodeAccess (.word o :: rest)
  | _ => none

/-- Selects the scalar operation named by the access attributes. Both forms
share the ordering and alignment grammar. -/
def decodeScalarAccess (as : List Attr) (plain marked : Memory.Ordering → Option Nat → Op) :
    Option Op :=
  match decodeVolatileAccess as with
  | some (o, a) => some (marked o a)
  | none => (decodeAccess as).map fun (o, a) => plain o a

/-- Reads a scalar load. A volatile load has the same address operand and result type. -/
def decodeLoad (as : List Attr) : List Ty → List Ty → Option Op
  | [.ptr n], [.int w] =>
    decodeScalarAccess as (fun o a => .load o w a n) (fun o a => .volatileLoad o (.int w) a n)
  | [.ptr n], [.ptr mp] =>
    decodeScalarAccess as (fun o a => .loadPtr o mp a n) (fun o a => .volatileLoad o (.ptr mp) a n)
  | [.ptr n], [.float e m] =>
    decodeScalarAccess as (fun o a => .loadFloat o e m a n) (fun o a => .volatileLoad o (.float e m) a n)
  | _, _ => none

-- The spellings of the examples above.
#guard decodeLoad [.word "nonatomic"] [.ptr 0] [.int 32] == some (.load .nonatomic 32 none 0)
#guard decodeLoad [.word "nonatomic", .app "align" [.int 4]] [.ptr 1] [.int 8] ==
  some (.load .nonatomic 8 (some 4) 1)
-- A pointer result loads a pointer of its memory.
#guard decodeLoad [.word "nonatomic"] [.ptr 0] [.ptr 2] == some (.loadPtr .nonatomic 2 none 0)
-- A float result loads a float of its format.
#guard decodeLoad [.word "nonatomic"] [.ptr 0] [.float 8 23] ==
  some (.loadFloat .nonatomic 8 23 none 0)
-- An atomic ordering and an alignment that is not a power of two decode;
-- validation rejects them.
#guard decodeLoad [.word "seq_cst"] [.ptr 0] [.int 64] == some (.load .seqCst 64 none 0)
#guard (decodeLoad [.word "nonatomic", .app "align" [.int 3]] [.ptr 0] [.int 32]).isSome
-- No ordering, a misspelled one, a negative alignment, a second pointer, or
-- an integer or float operand do not decode.
#guard (decodeLoad [] [.ptr 0] [.int 32]).isNone
#guard (decodeLoad [.word "relaxed"] [.ptr 0] [.int 32]).isNone
#guard (decodeLoad [.word "nonatomic", .app "align" [.int (-4)]] [.ptr 0] [.int 32]).isNone
#guard (decodeLoad [.word "nonatomic"] [.ptr 0, .ptr 0] [.int 32]).isNone
#guard (decodeLoad [.word "nonatomic"] [.float 8 23] [.float 8 23]).isNone
#guard (decodeLoad [.word "nonatomic"] [.int 64] [.int 32]).isNone

end Koan.Core
