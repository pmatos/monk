import Koan.Core.AsmScript
import Koan.Core.Text
import KoanRef.Lex.Cursor
import KoanRef.Read.Attr

/-!
# Keyed assembly rows in a scripted world

A key names the block, result signature, typed operands and readable allocations.
The usual Koan lexer and attribute parser read those fields and the answer.
A key uses program allocation IDs. A keyed answer refers to an allocation already
available on entry as `existing(memory, id)`, or to the `i`th allocation in its
own list of actions as `fresh(i)`. Ordinal handles from the ordered stream
therefore never change what a key or its answer names.
-/

namespace KoanRef.AsmKeyInput

open Koan Koan.Core Koan.Memory

private def natural : Attr → Option Nat
  | .int (.ofNat n) => some n
  | _ => none

private def reference : Attr → Option AsmRef
  | .app "existing" [m, a] => return .existing (← natural m) (← natural a)
  | .app "fresh" [i] => .fresh <$> natural i
  | _ => none

private def optional (read : Attr → Option α) : Attr → Option (Option α)
  | .word "none" => some none
  | a => some <$> read a

private def Scalar (α : Type) : Ty → Type
  | .ptr _ => PoisonOr (Option α × Int)
  | .int w => PoisonOr (BitVec w)
  | .float e m => PoisonOr (BitVec (floatWidth e m))

private def scalar {α : Type} (ref : Attr → Option α) : (t : Ty) → Attr → Option (Scalar α t)
  | .ptr _, .word "poison" => some .poison
  | .ptr _, .app "ptr" [r, .int o] => return .value (← optional ref r, o)
  | .ptr _, _ => none
  | .int _, .word "poison" => some .poison
  | .int w, a => do
    let .const w' bits ← Op.decode "const" [a] [] [.int w] | none
    if h : w' = w then some (.value (h ▸ bits)) else none
  | .float .., .word "poison" => some .poison
  | .float e m, .float lit => .value <$> decodeFloatLit e m lit
  | .float .., _ => none

private def argument : Attr → Option (DVal CoreDialect)
  | .app "val" [ty, a] => do
    match ← Ty.decode ty with
    | .int w => return ⟨.int w, ← scalar natural (.int w) a⟩
    | .float e m => return ⟨.float e m, ← scalar natural (.float e m) a⟩
    | .ptr n =>
      match ← scalar natural (.ptr n) a with
      | .poison => return ⟨.ptr n, .poison⟩
      | .value (p, o) => return ⟨.ptr n, .value ⟨p, o⟩⟩
  | _ => none

private def result (t : Ty) (a : Attr) : Option AsmValue := do
  match t with
  | .int w => return ⟨.int w, ← scalar reference (.int w) a⟩
  | .float e m => return ⟨.float e m, ← scalar reference (.float e m) a⟩
  | .ptr n => return ⟨.ptr n, ← scalar reference (.ptr n) a⟩

private def unit {α β : Type} (ref : Attr → Option α) (bits : Nat → β) (poison : β)
    (frag : Nat → Option α → Int → Nat → β) : Attr → Option β
  | .app "bits" [b] => bits <$> natural b
  | .word "poison" => some poison
  | .app "frag" [m, r, .int o, i] => return frag (← natural m) (← optional ref r) o (← natural i)
  | _ => none

private def readMemory : Attr → Option (AsmRead Nat)
  | .app "read" (m :: a :: us) => return ⟨← natural m, ← natural a,
      ← us.mapM (unit natural WUnit.bits .poison .frag)⟩
  | _ => none

private def action : Attr → Option AsmAction
  | .app "store" (r :: o :: us) => do
    let units ← us.mapM (unit reference AsmUnit.bits .poison .frag)
    return .store (← reference r) (← natural o) units
  | .app "alloc" [m, n, k] => return .alloc (← natural m) (← natural n) (← natural k)
  | .app "free" [r] => .free <$> reference r
  | _ => none

private def answer (types : List Ty) : Attr → Option (AsmResponse AsmAnswer)
  | .app "ub" [.str reason] => some (.ub reason)
  | .app "returned" [.app "values" vs, .app "actions" acts] => do
    guard (types.length == vs.length)
    return .returned ⟨← (types.zip vs).mapM (fun (t, a) => result t a), ← acts.mapM action⟩
  | _ => none

/-- Decode one complete row. Each readable allocation appears once, and
an observable instruction cannot be selected by a keyed row. -/
def entry (fields : List Attr) : Except String (AsmEntry Nat) := do
  let [.word "key", .app "asm" attrs, .app "results" rs, .app "args" args,
      .app "reads" reads, response] := fields
    | .error "expected key asm(...) results(...) args(...) reads(...) and a response"
  let some block := AsmBlock.read attrs | .error "invalid assembly block in key"
  if block.decl.effects.observable then throw "observable assembly takes an ordered answer"
  let some types := rs.mapM Ty.decode | .error "invalid assembly result type"
  let some values := args.mapM argument | .error "invalid typed assembly operand"
  let some snapshots := reads.mapM readMemory | .error "invalid assembly read snapshot"
  unless (snapshots.map fun r => (r.memory, r.alloc)).Nodup do throw "repeated assembly read allocation"
  let some reply := answer types response | .error "invalid keyed assembly response"
  if let .ub _ := reply then
    unless block.decl.effects.mayUB do throw "assembly block does not declare may_ub"
  pure (⟨block, types, values, snapshots⟩, reply)

/-- The Koan attrs on one whole script row, using the same streaming cursor
as the module reader. Requiring EOF prevents a lexer error or unexpected
trailing input from silently truncating the row. -/
private def attrs (line : String) : Except String (List Attr) := do
  let (fields, rest) ← (readAttrsC (LexCursor.start line) []).mapError (·.reason)
  match Cursor.uncons rest with
  | some (⟨.eof, _⟩, _) => pure (fields.map Prod.fst)
  | _ => .error "unexpected text in assembly row"

/-- Read a complete keyed response row. -/
def read (line : String) : Except String (AsmEntry Nat) := attrs line >>= entry

/-- An ordered assembly fault has exactly one quoted reason. The actual
instruction's permission to fault is checked when the response is consumed. -/
def orderedUB (line : String) : Except String String := do
  let [.word "ub", .str reason] ← attrs line.trimAscii.toString
    | .error "expected ub and one quoted reason"
  pure reason

/-- Remove the independent keyed rows before interpreting ordered events.
A blank line replaces each keyed row so that diagnostics from the ordered
reader retain their original world-file line numbers. -/
def split (text : String) : Except String (List (AsmEntry Nat) × String) :=
  go (text.splitOn "\n") 1 [] []
where
  go : List String → Nat → List (AsmEntry Nat) → List String →
      Except String (List (AsmEntry Nat) × String)
    | [], _, table, ordered => .ok (table, "\n".intercalate ordered.reverse)
    | line :: rest, n, table, ordered => do
      let first := line.trimAsciiStart.takeWhile (fun c => !c.isWhitespace)
      if first == "key".toSlice then
        let row ← (read line.trimAscii.toString).mapError (fun e => s!"line {n}: {e}")
        let table ← (insertAsmEntry table row).mapError (fun e => s!"line {n}: {e}")
        go rest (n + 1) table ("" :: ordered)
      else go rest (n + 1) table (line :: ordered)

end KoanRef.AsmKeyInput
