import Koan.Text.Lex
import KoanRef.AsmKeyInput
import KoanRef.Run

/-!
# Typed inputs to `koan-ref run`

Entry arguments and external replies share scalar literal parsing. Only a
world answer can name an escaped allocation by its handle. Actions may
create that handle before the call reads the typed reply.
-/

namespace KoanRef

open Koan

/-! # Arguments of a function

Arguments are spelled as constants are in text (`readArg`).
-/

/-- The `const` op that the text `s` spells at the type `t`: the spec's
lexer reads `s` as one token (`argAttr`, which `koan-ref` runs as
`argAttrP`, over positions), `Core.Op.decode` reads that as a `const`, and
the token is spelled exactly `s`, with nothing around it. -/
def constOpOf (t : Core.Ty) (s : String) : Option Core.Op := do
  let attr ← argAttr s
  if attr.print != s then none
  Core.Op.decode "const" [attr] [] [t]

/-- The constant that the text `s` spells at the type `iN` (`constOpOf`). -/
def constOf (w : Nat) (s : String) : Option (BitVec w) :=
  match constOpOf (.int w) s with
  | some (.const w' v) => if h : w' = w then some (h ▸ v) else none
  | _ => none

/-- The constant that the text `s` spells at the float type `float<e,m>`
(`constOpOf`): the one float literal of its bits. -/
def floatConstOf (e m : Nat) (s : String) : Option (BitVec (Core.floatWidth e m)) :=
  match constOpOf (.float e m) s with
  | some (.fconst e' m' v) => if h : e' = e ∧ m' = m then some (h.1 ▸ h.2 ▸ v) else none
  | _ => none

/-- An argument of type `t`: `poison` at any `iN`, any float type and any
`ptr<N>`, or a constant of an `iN` or a float type, spelled as `valueText`
spells it. At `ptr<N>`, `poison` is the only argument: no argument names
an allocation, so no pointer argument has provenance for one. A pointer that
`valueText` writes, `ptr(A, O)` or `ptr(none, O)`, is the one value of the
output that is no argument. -/
def readArg : (t : Core.Ty) → String → Except String ⟦t⟧
  | .int w, "poison" => pure (.poison : PoisonOr (BitVec w))
  | .int w, s => match constOf w s with
    | some v => pure (.value v : PoisonOr (BitVec w))
    | none => .error s!"{shown s} is not a value of type {tyText (.int w)}"
  | .float e m, "poison" => pure (.poison : PoisonOr (BitVec (Core.floatWidth e m)))
  | .float e m, s => match floatConstOf e m s with
    | some v => pure (.value v : PoisonOr (BitVec (Core.floatWidth e m)))
    | none => .error s!"{shown s} is not a value of type {tyText (.float e m)}"
  | .ptr _, "poison" => pure (.poison : PoisonOr Memory.Pointer)
  | .ptr n, s => .error s!"{shown s} is not a value of type {tyText (.ptr n)}"

/-- One argument for each type of `ts`. It reads them in a loop of tail
calls, with the values read so far in `acc`, the last first, so it takes no
stack per argument (pmatos/funk#405). -/
def readArgs (ts : List Core.Ty) (as : List String) : Except String (HVector toType ts) :=
  go ts as [] rfl
where
  go : (rest : List Core.Ty) → List String → (acc : List ((t : Core.Ty) × ⟦t⟧)) →
      (acc.map (·.1)).reverse ++ rest = ts → Except String (HVector toType ts)
    | [], [], acc, h => pure (ofRev acc (by simpa using h))
    | t :: rest, a :: as, acc, h => match readArg t a with
      | .ok v => go rest as (⟨t, v⟩ :: acc) (by simpa using h)
      | .error why => .error why
    | rest, as, _, _ => .error s!"{as.length} arguments are given for {rest.length} parameters"

/-- One argument for each type of `ts`, types of the sum of the core and
`gpu`, which are the core's, read as `readArgs` reads them. -/
def readGpuArgs (ts : List CoreGpu.Ty) (as : List String) : Except String (HVector toType ts) :=
  go ts as [] rfl
where
  go : (rest : List CoreGpu.Ty) → List String → (acc : List ((t : CoreGpu.Ty) × ⟦t⟧)) →
      (acc.map (·.1)).reverse ++ rest = ts → Except String (HVector toType ts)
    | [], [], acc, h => pure (ofRev acc (by simpa using h))
    | .inl t :: rest, a :: as, acc, h => match readArg t a with
      | .ok v => go rest as (⟨.inl t, v⟩ :: acc)
        (by rw [← h, List.map_cons, List.reverse_cons, List.append_assoc]; rfl)
      | .error why => .error why
    | .inr e :: _, _ :: _, _, _ => e.elim
    | rest, as, _, _ => .error s!"{as.length} arguments are given for {rest.length} parameters"

/-! # Scripted worlds -/

/-- One answer of a scripted world, the answer to one event: its results,
each spelled as `koan-ref run` spells a value, and the world's actions on
escaped memory, in order. -/
structure WorldAnswer where
  results : List String
  acts : List WorldAct
  deriving DecidableEq, Repr

/-- The words of a line, between spaces, tabs and a carriage return, so that
a script with CRLF line ends reads as one with LF. -/
def words (l : String) : List String :=
  ((l.map fun c => if c == '\t' || c == '\r' then ' ' else c).splitOn " ").filter (!·.isEmpty)

/-- A number spelled in ASCII decimal digits. -/
def natWord (w : String) : Option Nat := if w.all Char.isDigit then w.toNat? else none

/-- An integer spelled in ASCII decimal digits, after a `-` when it is
negative. -/
def intWord (w : String) : Option Int :=
  if w.startsWith "-" then (natWord (w.drop 1).toString).map (- ·) else (natWord w).map Int.ofNat

/-- A unit that the world writes: `0x` and hexadecimal digits for its bits,
`poison`, or `frag(M,H,O,I)`, the fragment `I` of a pointer of the memory
numbered `M` into the escaped allocation of handle `H`, or `none`, at the
offset `O`. -/
def wunitWord (w : String) : Option WUnit :=
  if w == "poison" then some .poison
  else if w.startsWith "0x" then (hexBits w).map .bits
  else if w.startsWith "frag(" && w.endsWith ")" then
    match ((w.drop 5).dropEnd 1).toString.splitOn "," with
    | [m, h, o, i] => do
      let h' ← if h == "none" then some none else (natWord h).map some
      pure (.frag (← natWord m) h' (← intWord o) (← natWord i))
    | _ => none
  else none

/-- The units of a `store`, read in a loop of tail calls, so that a line of
many units takes no stack per unit. -/
def wunitWords : List String → List WUnit → Option (List WUnit)
  | [], acc => some acc.reverse
  | w :: ws, acc => match wunitWord w with
    | some u => wunitWords ws (u :: acc)
    | none => none

/-- The world's action that a line spells: `store H O U...`, `alloc M N K`
or `free H`. -/
def worldActWords : List String → Option WorldAct
  | "store" :: h :: o :: us => do
    pure (.store (← natWord h) (← natWord o) (← wunitWords us []))
  | ["alloc", m, n, k] => do pure (.alloc (← natWord m) (← natWord n) (← natWord k))
  | ["free", h] => do pure (.free (← natWord h))
  | _ => none

namespace CallbackCalls
open Koan

/-- An answer or a named callback request, plus its argument words and
ordered world actions. Only the name uses the Koan symbol grammar. -/
structure Raw where
  target : Option Name
  body : WorldAnswer
  deriving DecidableEq, Repr

/-- Only the leading symbol uses Koan lexical quoting. The remaining
arguments use the existing typed world-value reader, including ptr(H, O). -/
def callbackHead (tail : List Char) : Except String (Name × List String) := do
  let '@' :: rest := tail.dropWhile Char.isWhitespace | throw "expected a callback symbol beginning with @"
  let (token, rest, _) ← (Text.lexAt rest ⟨0, 0⟩).mapError (·.reason)
  let .sym name := token | throw "expected a callback symbol, found a location reference"
  unless rest.1.head?.all Char.isWhitespace do throw "expected whitespace after the callback symbol"
  return (name, words (String.ofList rest.1))

def read (text : String) : Except String (List Raw) := go (text.splitOn "\n") 1 []
where
  go : List String → Nat → List Raw → Except String (List Raw)
    | [], _, acc => .ok (acc.reverse.map fun a => { a with body.acts := a.body.acts.reverse })
    | line :: ls, n, acc =>
      match words line with
      | [] => go ls (n + 1) acc
      | first :: rest =>
        if first.startsWith "#" then go ls (n + 1) acc
        else if first == "answer" then go ls (n + 1) (⟨none, ⟨rest, []⟩⟩ :: acc)
        else if first == "callback" then do
          let tail := (line.toList.dropWhile Char.isWhitespace).drop "callback".length
          let (name, values) ← (callbackHead tail).mapError (fun e => s!"line {n}: {e}")
          go ls (n + 1) (⟨some name, ⟨values, []⟩⟩ :: acc)
        else match worldActWords (first :: rest), acc with
          | some act, a :: acc => go ls (n + 1) ({a with body.acts := act :: a.body.acts} :: acc)
          | some _, [] => throw s!"line {n}: an action of the world comes before any response"
          | none, _ => throw s!"line {n}: {shown line} is not an answer, a callback or an action of the world"

end CallbackCalls
/-- One ordered line of a scripted world: an answer with its actions, or
`ub "reason"`, a fault that only assembly declaring `may_ub` accepts. -/
inductive WorldRow where
  | answer (a : WorldAnswer)
  | callback (a : CallbackCalls.Raw)
  | fault (reason : String)
  deriving DecidableEq, Repr

/-- A scripted world: its ordered lines, and the keyed rows that answer
assembly without `observable` (`AsmKeyInput`). -/
structure ScriptWorld where
  rows : List WorldRow
  keyed : List (Core.AsmEntry Nat) := []

/-- A world of answers only. -/
def ScriptWorld.ofAnswers (answers : List WorldAnswer) : ScriptWorld := ⟨answers.map .answer, []⟩

/-- The ordered lines that a text spells, one line at a time: `answer`
then the results of the next event's answer, each spelled as a value;
then that answer's actions on escaped memory, one per line, in order; or
`ub` and a quoted reason. A line that is blank, or whose first word starts
with `#`, says nothing. It reads the lines in a loop of tail calls, so it
takes no stack per line. -/
def readWorldRows (text : String) : Except String (List WorldRow) :=
  go (text.splitOn "\n") 1 []
where
  go : List String → Nat → List WorldRow → Except String (List WorldRow)
    | [], _, acc => .ok (acc.reverse.map fun
        | .answer a => .answer { a with acts := a.acts.reverse }
        | .callback a => .callback { a with body.acts := a.body.acts.reverse }
        | .fault r => .fault r)
    | l :: ls, n, acc => match words l, acc with
      | [], _ => go ls (n + 1) acc
      | w :: ws, acc =>
        if w.startsWith "#" then go ls (n + 1) acc
        else if w == "answer" then go ls (n + 1) (.answer ⟨ws, []⟩ :: acc)
        else if w == "ub" then do
          let reason ← (AsmKeyInput.orderedUB l).mapError (s!"line {n}: " ++ ·)
          go ls (n + 1) (.fault reason :: acc)
        else if w == "callback" then do
          let [raw] ← CallbackCalls.read l | .error s!"line {n}: expected one callback response"
          go ls (n + 1) (.callback raw :: acc)
        else match worldActWords (w :: ws), acc with
          | some act, .answer a :: acc => go ls (n + 1) (.answer { a with acts := act :: a.acts } :: acc)
          | some act, .callback a :: acc =>
            go ls (n + 1) (.callback { a with body.acts := act :: a.body.acts } :: acc)
          | some _, .fault _ :: _ => .error s!"line {n}: a ub line has no actions of the world"
          | some _, [] => .error s!"line {n}: an action of the world comes before any answer"
          | none, _ => .error s!"line {n}: {shown l} is not an answer, a callback or an action of the world"

/-- The scripted world that a text spells: its keyed rows, wherever they
are, and its ordered lines (`readWorldRows`). -/
def readWorld (text : String) : Except String ScriptWorld := do
  let (keyed, ordered) ← AsmKeyInput.split text
  pure ⟨← readWorldRows ordered, keyed⟩

/-- A pointer written with a world handle in the place of an allocation
id, using the same spelling as `ptrText`. -/
def readWorldPointer (text : String) : Option Memory.Pointer := do
  guard (text.startsWith "ptr(" && text.endsWith ")")
  let [h, o] := ((text.drop 4).dropEnd 1).toString.splitOn ", " | none
  let handle ← if h == "none" then some none else (natWord h).map some
  let p := (⟨handle, ← intWord o⟩ : Memory.Pointer)
  guard (ptrText p == text)
  pure p

/-- One value in a world reply, at the result type the call gives. Its
pointer still refers to a world handle. `Core.readReply` resolves that
handle in the memory left by the answer's actions. -/
def readWorldValue (t : Core.Ty) (s : String) : Except String (DVal CoreDialect) := do
  match t with
  | .ptr n =>
    if let some p := readWorldPointer s then pure ⟨.ptr n, (PoisonOr.value p : PoisonOr Memory.Pointer)⟩
    else pure ⟨.ptr n, ← readArg (.ptr n) s⟩
  | _ => pure ⟨t, ← readArg t s⟩

/-- Pair the two words of the canonical `ptr(H, O)` spelling in an answer.
Ordinary words stay separate, including multiple pointer results on a line. -/
def resultWords (ws : List String) : List String := go ws []
where
  go : List String → List String → List String
    | first :: second :: rest, acc =>
      if first.startsWith "ptr(" && first.endsWith "," then go rest ((first ++ " " ++ second) :: acc)
      else go (second :: rest) (first :: acc)
    | [w], acc => (w :: acc).reverse
    | [], acc => acc.reverse

/-- Read exactly one result per type, preserving the order of the declaration. -/
def readWorldValues (types : List Core.Ty) (texts : List String) : Except String Core.Reply :=
  go types texts []
where
  go : List Core.Ty → List String → Core.Reply → Except String Core.Reply
    | [], [], acc => .ok acc.reverse
    | t :: ts, word :: ws, acc => do go ts ws ((← readWorldValue t word) :: acc)
    | _, _, _ => .error s!"the line gives {texts.length} values for {types.length} types"

/-- Read the values in one external response at the actual result types.
The declaration rule applies and validates the actions and translates the
world's pointer handles after those actions. -/
def typedAnswer : Gpu.ReadAnswer WorldAnswer := fun ts ans => do
  pure (← readWorldValues ts (resultWords ans.results), ans.acts)

/-- An ordered line as the answer to a call: `ub` and callback lines answer
no assembly-free external call. -/
def callAnswer : Gpu.ReadAnswer WorldRow
  | ts, .answer a => typedAnswer ts a
  | _, .callback _ => .error "a callback line answers no assembly-free call"
  | _, .fault _ => .error "a ub line answers only assembly"

/-- An ordered line as the answer to observable assembly at its result
types: it returns, or it is the fault of a `ub` line. -/
def asmAnswer : Gpu.ReadAsm WorldRow
  | ts, .answer a => .returned <$> typedAnswer ts a
  | _, .callback _ => .error "a callback line answers no assembly"
  | _, .fault r => .ok (.ub r)

end KoanRef
