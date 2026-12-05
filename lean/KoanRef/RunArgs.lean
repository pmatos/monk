import KoanRef.RunWorldAsm
import KoanRef.ReachWalk

/-!
The command line of `koan-ref run`
(`docs/decisions/koan-ref-command-line.md#koan-ref-run`):

`koan-ref run [--fuel N] [--choices C,C,... | --exhaustive [--choice-bits B] [--nans V,V,...]
| --seed S]
[--work-item-id X,Y,Z] [--work-group-id X,Y,Z] [--work-group-size X,Y,Z]
[--num-work-groups X,Y,Z] [--world WORLD] FILE @FUNC [ARG...]`

Options may come anywhere before `--`, which ends them, and each takes the
next argument as its value. An argument such as `-5` is not an option.

* `--fuel N`: the fuel budget, N steps.
* `--choices C,C,...`: scripted mode's choice sequence, the choices in the
  order the run makes them, separated by commas, with no spaces. Each is
  spelled as a constant of its choice's type: `true` or `false` at `i1`,
  signed decimal at every other width. The empty text is the empty
  sequence, which is the default.
* `--exhaustive`: exhaustive mode instead of scripted mode.
* `--choice-bits B`: exhaustive mode's choice budget, B bits in all on one
  path; 16 by default.
* `--nans V,V,...`: with `--exhaustive`, try at each NaN choice only the
  positive quiet NaN and each `V` that is a NaN of its format
  (`Gpu.exhaustiveNaN`). Each `V` is a bit pattern, `0x` and lowercase
  hexadecimal digits, separated by commas, with no spaces; the empty text gives none.
* `--seed S`: sampled mode instead of scripted mode: each choice is drawn
  from a generator seeded with S, from 0 to 2^64 - 1.
* `--world WORLD`: the scripted world that the file WORLD holds: the run
  reports the trace of each path and, at a return, what escaped and the
  memory an observer reaches (`docs/decisions/koan-ref-run-end.md`). An
  entry that reaches inline assembly reads it with `KoanRef.readWorld`:
  answers, `ub` lines and keyed `asm` rows. Any other entry reads it with
  `KoanRef.CallbackCalls.read`: answers, callbacks and actions.
* `--work-item-id X,Y,Z`, `--work-group-id X,Y,Z`, `--work-group-size X,Y,Z`
  and `--num-work-groups X,Y,Z`: the work-item that the run runs, the input
  that the ops of `gpu` read (`Gpu.WorkItem`), each a number in each of the
  dimensions `gpu.x`, `gpu.y` and `gpu.z`. By default every id is 0 and
  every size 1. The work-item must be one of its grid (`Gpu.WorkItem.Valid`).

N, B, S, X, Y and Z are ASCII decimal digits. `--choices`, `--exhaustive` and
`--seed` go one at a time, and `--choice-bits` and `--nans` need `--exhaustive`.
-/

namespace KoanRef

open Koan

/-- The arguments of `run`: its fuel, its mode, its file, the function and
the function's arguments. -/
structure RunArgs where
  fuel : Nat
  mode : Mode
  file : String
  func : String
  args : List String
  workItem : Gpu.WorkItem := .single
  world : Option String := none

/-- The options of `run` read so far. -/
structure RunOptions where
  fuel : Nat := defaultFuel
  choices : Option String := none
  exhaustive : Bool := false
  budget : Option Nat := none
  seed : Option Nat := none
  nans : Option (List Nat) := none
  workItem : Gpu.WorkItem := .single
  world : Option String := none

/-- The number that the value `n` of the option `opt` spells: ASCII decimal
digits. -/
def optionNat (opt what n : String) : Except String Nat :=
  match if n.all Char.isDigit then n.toNat? else none with
  | some k => .ok k
  | none => .error s!"{opt} takes {what}, not {shown n}"

/-- The choices that `--choices` spells: none for the empty text, and
otherwise the texts between its commas. -/
def choiceList (s : String) : List String := if s.isEmpty then [] else s.splitOn ","

/-- The NaNs that `--nans` spells: none for the empty text, and otherwise
the bit pattern between each pair of commas. An error names the first
text that is no bit pattern. -/
def nanList (v : String) : Except String (List Nat) :=
  if v.isEmpty then .ok [] else (v.splitOn ",").mapM fun n => match hexBits n with
    | some b => .ok b
    | none => .error s!"--nans takes bit patterns, as 0x7fc00000,0xffc00000, not {shown n}"

/-- The three numbers that the value `v` of the work-item option `opt`
spells, one per dimension: ASCII decimal digits below 2^32, joined by
commas. -/
def dims (opt v : String) : Except String (Gpu.Dim → Nat) :=
  let why := s!"{opt} takes three numbers below 2^32, as X,Y,Z, not {shown v}"
  match (v.splitOn ",").mapM fun n => if n.all Char.isDigit then n.toNat? else none with
  | some [x, y, z] =>
    if x < 2 ^ 32 ∧ y < 2 ^ 32 ∧ z < 2 ^ 32 then .ok fun | .x => x | .y => y | .z => z
    else .error why
  | _ => .error why

/-- The options that give the work-item, each with the numbers of the
work-item that it sets. -/
def workItemOptions : List (String × (Gpu.WorkItem → (Gpu.Dim → Nat) → Gpu.WorkItem)) :=
  [("--work-item-id", fun w v => { w with itemId := v }),
    ("--work-group-id", fun w v => { w with groupId := v }),
    ("--work-group-size", fun w v => { w with groupSize := v }),
    ("--num-work-groups", fun w v => { w with numGroups := v })]

/-- Why the work-item is not one of its grid, in the first dimension where
it is not. -/
def workItemProblem (w : Gpu.WorkItem) : Option String :=
  if decide w.Valid then none else some <| ([(Gpu.Dim.x, "x"), (.y, "y"), (.z, "z")].findSome?
    fun (d, n) =>
      if w.itemId d ≥ w.groupSize d then
        some s!"the work-item id {w.itemId d} in {n} is not below the work-group size {w.groupSize d}"
      else if w.groupId d ≥ w.numGroups d then
        some s!"the work-group id {w.groupId d} in {n} is not below the number of work-groups {w.numGroups d}"
      else none).getD "the work-item is not one of its grid"

/-- Reads the arguments of `run`. -/
def runArgs (args : List String) : Except String RunArgs := go true {} [] args
where
  go (options : Bool) (o : RunOptions) (pos : List String) : List String → Except String RunArgs
    | [] => do
      let mode ← match o.choices, o.exhaustive, o.budget, o.seed with
        | some _, true, _, _ => .error "--choices does not go with --exhaustive"
        | _, true, _, some _ => .error "--seed does not go with --exhaustive"
        | some _, false, _, some _ => .error "--seed does not go with --choices"
        | _, false, some _, _ => .error "--choice-bits needs --exhaustive"
        | _, false, _, _ => if o.nans.isSome then .error "--nans needs --exhaustive" else
          match o.choices, o.seed with
          | none, some s => .ok (.sampled s)
          | cs, _ => .ok (.scripted (choiceList (cs.getD "")))
        | none, true, b, none => .ok (match o.nans with
          | some ns => .exhaustiveNaN (b.getD defaultChoiceBits) ns
          | none => .exhaustive (b.getD defaultChoiceBits))
      if let some why := workItemProblem o.workItem then .error why
      match pos.reverse with
      | file :: func :: rest => .ok ⟨o.fuel, mode, file, func, rest, o.workItem, o.world⟩
      | [_] => .error "no @FUNC given"
      | [] => .error "no FILE given; use - for standard input"
    | a :: rest =>
      if options && a == "--" then go false o pos rest
      else if options && a == "--exhaustive" then go options { o with exhaustive := true } pos rest
      else if let (some set, true) := (workItemOptions.lookup a, options) then
        match rest with
        | v :: rest' => do go options { o with workItem := set o.workItem (← dims a v) } pos rest'
        | [] => .error s!"{a} takes three numbers below 2^32, as X,Y,Z"
      else if options && (a == "--fuel" || a == "--choices" || a == "--choice-bits" ||
          a == "--seed" || a == "--nans" || a == "--world") then
        match rest with
        | v :: rest' => do
          let o' ← match a with
            | "--fuel" => do pure { o with fuel := ← optionNat a "a number of steps" v }
            | "--choice-bits" => do pure { o with budget := some (← optionNat a "a number of bits" v) }
            | "--seed" => do
              let s ← optionNat a "a number below 2^64" v
              if s < 2 ^ 64 then pure { o with seed := some s }
              else .error s!"--seed takes a number below 2^64, not {shown v}"
            | "--nans" => do pure { o with nans := some (← nanList v) }
            | "--world" => pure { o with world := some v }
            | _ => pure { o with choices := some v }
          go options o' pos rest'
        | [] => .error (match a with
          | "--fuel" => "--fuel takes a number of steps"
          | "--choice-bits" => "--choice-bits takes a number of bits"
          | "--seed" => "--seed takes a number below 2^64"
          | "--nans" => "--nans takes a list of bit patterns"
          | "--world" => "--world takes a file, WORLD"
          | _ => "--choices takes a list of choices")
      else if options && a.startsWith "--" then .error s!"unknown option {shown a}"
      else go options o (a :: pos) rest

/-! # What `koan-ref run` reports on a file -/

/-- A scripted world as `run` is given it: read for the callback machine,
or the text of a file, `what`, read once the entry is known. -/
inductive WorldInput where
  | calls (script : List CallbackCalls.Raw)
  | text (what text : String)

/-- Run the entry `f` of `n` at a scripted world. An entry that reaches
inline assembly runs on the assembly machine (`worldRun`), and any other
on the callback machine. The assembly machine answers no callback, and the
callback machine runs no assembly, so a script whose callbacks reach
inline assembly, or that calls back into an entry that reaches it, is
refused (#197). The assembly machine selects no volatile access, whose
world-free rule is a stand-in, so an entry that reaches both is refused
too (#197). -/
def runWorldInput [Gpu.WorkItem] (n : Module CoreGpu) (f : Func CoreGpu)
    (vs : HVector toType (f.params.map (·.2))) (fuel : Nat) (world : WorldInput) (mode : Mode)
    (name : String) : RunReport :=
  let access : CallbackWorld.Permissions CoreGpu := ⟨fun f => f.linkage == .exported, (·.nocallback)⟩
  let unread (what why : String) : RunReport := { err := s!"koan-ref: {what}: {why}", status := 2 }
  let reaches (g : Func CoreGpu) := n.table.reachesOp Gpu.opAssembly g
  let both := reaches f && n.table.reachesOp Gpu.opVolatile f
  let mixed : RunReport := { err := s!"koan-ref: {name}: a run that reaches both inline assembly and a " ++
    "volatile access does not run yet (#197)", status := 2 }
  let refused (why : String) : RunReport := { err := s!"koan-ref: {name}: {why} yet (#197)", status := 2 }
  let calls (script : List CallbackCalls.Raw) : RunReport :=
    let targets := script.filterMap (·.target)
    match targets.find? fun t => (n.table.func? t).any reaches with
    | some t => refused s!"the callback to @{t} reaches inline assembly, which a callback does not run"
    | none =>
      if !reaches f then CallbackCalls.run n access f vs fuel script mode name
      else if both then mixed
      else if targets.isEmpty then worldRun n f vs fuel (.ofAnswers (script.map (·.body))) mode name
      else refused "a run that reaches inline assembly takes no callback"
  match world with
  | .calls script => calls script
  | .text what t =>
    if both then mixed
    else if reaches f then
      match readWorld t with
      | .error why => unread what why
      | .ok script => worldRun n f vs fuel script mode name
    else match CallbackCalls.read t with
      | .error why => unread what why
      | .ok script => calls script

/-- What `koan-ref run` reports on the bytes of `file`: it runs the function
that `func` names, a function of the module or a kernel of one of its
nested modules (`findFunc`), as the work-item `w`, on the arguments `args`,
with `fuel` steps, in the mode `mode`, and with the scripted world `world`
when it is given one. -/
def runBytesWithInput (file : String) (bytes : ByteArray) (fuel : Nat) (func : String)
    (args : List String) (mode : Mode := .scripted []) (w : Gpu.WorkItem := .single)
    (world : Option WorldInput := none) : RunReport :=
  letI := w
  match parseBytes (d := CoreGpu) bytes with
  | .error e => { err := s!"{file}:{e.pos.line}:{e.pos.col}: parse error: {e.reason}", status := 1 }
  | .ok m =>
    let what := if file == "-" then "standard input" else shown file
    match findFunc m func with
    | none => { err := s!"koan-ref: {what} has no function {shown func}", status := 2 }
    | some (n, f) =>
      let ts := f.params.map (·.2)
      let name := func
      if ts.length ≠ args.length then
        { err := s!"koan-ref: {shown func} takes {arguments ts.length}, not {args.length}",
          status := 2 }
      else match readGpuArgs ts args, mode, world with
        | .error why, _, _ => { err := s!"koan-ref: {why}", status := 2 }
        | .ok vs, .scripted cs, none =>
          scriptedReport name (Gpu.scripted constOf n f vs fuel cs)
        | .ok vs, .exhaustive b, none =>
          exhaustiveReport name b (Gpu.exhaustive n f vs fuel b)
        | .ok vs, .exhaustiveNaN b nans, none =>
          exhaustiveNaNReport name b (Gpu.exhaustiveNaN n f vs fuel b nans)
        | .ok vs, .sampled s, none =>
          sampledReport name (Gpu.sampled draw n f vs fuel ⟨s.toUInt64⟩)
        | .ok vs, mode, some script => runWorldInput n f vs fuel script mode name

/-- `runBytesWithInput` with a script already read for the callback machine. -/
def runBytesWithWorld (file : String) (bytes : ByteArray) (fuel : Nat) (func : String)
    (args : List String) (mode : Mode := .scripted []) (w : Gpu.WorkItem := .single)
    (world : Option (List CallbackCalls.Raw) := none) : RunReport :=
  runBytesWithInput file bytes fuel func args mode w (world.map .calls)

/-- Execute a program with an answer-only script supplied directly by a caller. -/
def runBytes (file : String) (bytes : ByteArray) (fuel : Nat) (func : String)
    (args : List String) (mode : Mode := .scripted []) (w : Gpu.WorkItem := .single)
    (world : Option (List WorldAnswer) := none) : RunReport :=
  runBytesWithWorld file bytes fuel func args mode w (world.map (·.map fun answer => ⟨none,answer⟩))

end KoanRef
