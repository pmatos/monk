import Koan.Core.FieldShape
import Koan.Core.Signature
import Koan.Validation.Layout

/-!
# The classes of an aggregate that passes by value

A proper tail call counts the stack bytes of its callee's arguments and of
its caller's by System V AMD64 (Q2 A of #54). An argument marked `byval`
passes an aggregate (#53), and System V places it by the classes of its
eightbytes, as `src/monk_x86_64/abi/aggregate.mojo` computes them and
`docs/decisions/x86-64-backend-abi.md#aggregates` gives them. The rule reads
the layout in bytes, so it classifies only a layout of 8-bit units, which
the x86-64 backend passes. Each eightbyte of the layout gets a class from
the fields that overlap it, merged by the psABI's rules (section 3.2.3), and
the psABI's cleanup then passes some aggregates in memory:

* INTEGER for an integer or a pointer, of any width;
* SSE for `f16`, `bf16`, `f32` and `f64`; SSE then SSEUP for `f128`;
  X87 then X87UP for `float(15, 64)`; INTEGER for any other float format;
* an aggregate of more than two eightbytes, or one with a MEMORY
  eightbyte, an X87UP not after X87, or, as an argument, any X87, passes in
  memory; an SSEUP not after SSE or SSEUP becomes SSE.
-/

namespace Koan.Core

/-- The class of one eightbyte, by the psABI's names. -/
inductive Word where
  | noClass
  | integer
  | sse
  | sseUp
  | x87
  | x87Up
  | memory
  deriving DecidableEq, Repr

/-- Whether a class is one of the x87's. -/
def Word.isX87 (w : Word) : Bool := w = .x87 || w = .x87Up

/-- The class of an eightbyte that values of the classes `a` and `b`
overlap, by the psABI's rules in their order: equal classes stay; `NO_CLASS`
gives way; MEMORY wins; then INTEGER; then an x87 class with another gives
MEMORY; and SSE otherwise. -/
def Word.merge (a b : Word) : Word :=
  if a = b then a
  else if a = .noClass then b
  else if b = .noClass then a
  else if a = .memory || b = .memory then .memory
  else if a = .integer || b = .integer then .integer
  else if a.isX87 || b.isX87 then .memory
  else .sse

/-- The classes of the eightbytes of one value of a core type, from its
first. -/
def fieldWords : Ty → List Word
  | .int _ => [.integer]
  | .ptr _ => [.integer]
  | .float e m =>
    if (e = 5 ∧ m = 10) ∨ (e = 8 ∧ m = 7) ∨ (e = 8 ∧ m = 23) ∨ (e = 11 ∧ m = 52) then [.sse]
    else if e = 15 ∧ m = 112 then [.sse, .sseUp]
    else if e = 15 ∧ m = 64 then [.x87, .x87Up]
    else [.integer]

/-- Merges the classes `own` of one value that takes `units` bytes from the
byte `start` into the classes `ws` of the eightbytes. Bytes past the last
eightbyte change nothing. -/
def mergeValue (own : List Word) (start units : Nat) (ws : List Word) : List Word :=
  (List.range (min (start + units) (8 * ws.length) - start)).foldl (fun ws j =>
    ws.modify ((start + j) / 8) (·.merge (own.getD (min (j / 8) (own.length - 1)) .integer))) ws

/-- Merges each value of the field `f` of a layout of the memory `n` into
the classes `ws`, or none when the core view does not name its type. A
field's element from the 16th on starts past two eightbytes, so the merge
reads at most 16. -/
def mergeField (v : DialectView CoreDialect host) (lay : Nat → MemLayout) (n : Nat)
    (ws : Option (List Word)) (f : Field host) : Option (List Word) := do
  let ws ← ws
  let t ← v.ty f.ty
  let (u, al) ← t.fieldShape lay n
  pure ((List.range (min (f.count.getD 1) 16)).foldl
    (fun ws k => mergeValue (fieldWords t) (f.offset + k * roundUp u al) u ws) ws)

/-- The psABI's cleanup of the merged classes, after the class `prev` of the
eightbyte before: none when the aggregate passes in memory. -/
def cleanup (result : Bool) : Option Word → List Word → Option (List Word)
  | _, [] => some []
  | prev, w :: ws =>
    if w = .memory then none
    else if w = .x87Up && prev != some .x87 then none
    else if w = .x87 && (!result || ws.head? != some .x87Up) then none
    else
      let w' := if w = .sseUp && prev != some .sse && prev != some .sseUp then .sse else w
      (cleanup result (some w') ws).map (w' :: ·)

/-- An aggregate that passes by value: whether it passes in memory, the
class of each eightbyte when it does not, and its size and alignment in
bytes. -/
structure ByValue where
  inMemory : Bool
  words : List Word
  size : Nat
  align : Nat
  deriving DecidableEq, Repr

/-- The classes of the layout `a` as an argument, or as a result when
`result`, in a module whose memories have the entries `lay`: none when its
memory's units are not 8 bits or the core view does not name a field's type.
A layout of size 0 passes nothing, and one of more than 16 bytes passes in
memory. -/
def classify (v : DialectView CoreDialect host) (lay : Nat → MemLayout) (a : Aggregate host)
    (result : Bool) : Option ByValue :=
  if (lay a.mem).unit != 8 then none
  else if a.size = 0 then some ⟨false, [], 0, a.align⟩
  else if 16 < a.size then some ⟨true, [], a.size, a.align⟩
  else do
    let ws ← a.fields.foldl (mergeField v lay a.mem)
      (some (List.replicate ((a.size + 7) / 8) .noClass))
    pure (match cleanup result none ws with
      | some ws => ⟨false, ws, a.size, a.align⟩
      | none => ⟨true, [], a.size, a.align⟩)

/-- Whether eightbytes of the classes `ws` may pass in registers: each
`NO_CLASS`, INTEGER or SSE, an SSEUP only after SSE or SSEUP, and for a result
X87 then X87UP. -/
def fitsRegs (result : Bool) : Option Word → List Word → Bool
  | _, [] => true
  | prev, w :: ws =>
    (match w with
      | .sseUp => prev = some .sse || prev = some .sseUp
      | .x87 => result && ws.head? = some .x87Up
      | .x87Up => result && prev = some .x87
      | .memory => false
      | .noClass | .integer | .sse => true) && fitsRegs result (some w) ws

/-- Whether an aggregate result of the classes `b` comes back in registers,
so that its caller passes no address of its memory. -/
def ByValue.returned (b : ByValue) : Bool := !b.inMemory && fitsRegs true none b.words

end Koan.Core
