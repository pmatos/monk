import KoanRef.RunArgs

/-!
Tests of assembly in `koan-ref run --world` on `KoanRef.runBytesWithInput`
(`docs/decisions/koan-ref-run-end.md#assembly-responses`). Every entry runs
on the one callback machine with assembly (`KoanRef.AsmCallbackCalls`). A
callee entered twice consults the keyed row each time and consumes the next
ordered line at its observable block, and a callback does the same, from the
same cursor and the same table as the run around it. A `ub` line ends the
run at a block that declares `may_ub`, inside a callback too, and an answer
that a block's effects do not allow fits no run. An entry that reaches both
assembly and a volatile access runs.
-/

namespace KoanTest.WorldAsm

open Koan KoanRef

def program : String := r#"target "host"

extern @ext() -> i8 {
}

extern @sort(%cb: ptr) {
}

func @nested() -> i16 {
^entry:
  %x: i8 = asm "host" "pure" "" clobbers() effects() @0
  %y: i16 = asm "host" "io" "" clobbers() effects(observable) %x @0
  ret %y @0
}

func @entry() -> i16 {
^entry:
  %x: i16 = call @nested @0
  %y: i16 = call @nested @0
  ret %y @0
}

func @fault() {
^entry:
  asm "host" "trap" "" clobbers() effects(observable, may_ub) @0
  ret @0
}

func @strict() {
^entry:
  asm "host" "nop" "" clobbers() effects(observable) @0
  ret @0
}

func @call() -> i8 {
^entry:
  %x: i8 = call @ext @0
  ret %x @0
}

func @mixed() -> i8 {
^entry:
  %p: ptr = alloca stack i8 @0
  asm "host" "nop" "" clobbers() effects(observable) @0
  %x: i8 = load nonatomic volatile %p @0
  ret %x @0
}

func @both() -> i8 {
^entry:
  %x: i8 = call @ext @0
  %f: ptr = funcaddr @cb @0
  call @sort %f @0
  asm "host" "nop" "" clobbers() effects(observable) @0
  ret %x @0
}

func export @cb(%x: i8) -> i16 {
^entry:
  %y: i16 = call @nested @0
  ret %y @0
}

func export @trap(%x: i8) {
^entry:
  asm "host" "trap" "" clobbers() effects(observable, may_ub) @0
  ret @0
}

func @outer() -> i16 {
^entry:
  %k: i8 = asm "host" "pure" "" clobbers() effects() @0
  %f: ptr = funcaddr @cb @0
  call @sort %f @0
  %y: i16 = asm "host" "io" "" clobbers() effects(observable) %k @0
  ret %y @0
}

func @faulting() {
^entry:
  %f: ptr = funcaddr @trap @0
  call @sort %f @0
  ret @0
}

locs {
  @0 = unknown
}
"#

def key : String :=
  r#"key asm("host", "pure", "", clobbers(), effects()) results(i8) args() reads() returned(values(7), actions())"#

def run (func : String) (script : String) : RunReport :=
  runBytesWithInput "asm.koan" program.toUTF8 defaultFuel func [] (.scripted []) .single
    (some (.text "world" script))

/-- The event of the observable block of `@nested`, whose operand is the keyed 7. -/
def ioEvent : String :=
  r#"{"kind":"asm","target":"host","template":"io","constraints":"","clobbers":[],"# ++
  r#""effects":"effects(observable)","results":["i16"],"args":[{"type":"i8","value":"7"}],"reads":[]}"#

def trapEvent : String :=
  r#"{"kind":"asm","target":"host","template":"trap","constraints":"","clobbers":[],"# ++
  r#""effects":"effects(observable, may_ub)","results":[],"args":[],"reads":[]}"#

def nopEvent : String :=
  r#"{"kind":"asm","target":"host","template":"nop","constraints":"","clobbers":[],"# ++
  r#""effects":"effects(observable)","results":[],"args":[],"reads":[]}"#

def extEvent : String := r#"{"kind":"call","callee":"ext","args":[],"seen":[]}"#

def sortEvent : String := r#"{"kind":"call","callee":"sort","args":[{"type":"ptr","value":"ptr(0, 0)"}],"seen":[[]]}"#

def value (ty v : String) : String := "{\"type\":\"" ++ ty ++ "\",\"value\":\"" ++ v ++ "\"}"

def answer (vs : List String) : String := "{\"values\":[" ++ ",".intercalate vs ++ "],\"actions\":[]}"

def step (event answer : String) : String := "{\"event\":" ++ event ++ ",\"answer\":" ++ answer ++ "}"

/-- A request for the callback `@cb x`, whose observable block, and so the
callback, gives `v`. `seen` is what the return exposes of the call's pointers. -/
def cbRequest (x v seen : String) : String :=
  "{\"callee\":\"cb\",\"args\":[" ++ value "i8" x ++ "],\"actions\":[],\"trace\":[" ++
  step ioEvent (answer [value "i16" v]) ++ "],\"returned\":{\"values\":[" ++ value "i16" v ++
  "],\"seen\":" ++ seen ++ "}}"

/-- The call to `@sort` with its callback requests, and the call's empty answer. -/
def sortStep (requests : List String) : String :=
  "{\"event\":" ++ sortEvent ++ ",\"callbacks\":[" ++ ",".intercalate requests ++ "],\"answer\":" ++
  answer [] ++ "}"

/-- The function allocation that a callback's address escapes into. -/
def fnMemory (alloc : Nat) : String :=
  "\"escaped\":[{\"memory\":0,\"alloc\":" ++ toString alloc ++ "}],\"memory\":[{\"memory\":0,\"alloc\":" ++
  toString alloc ++ ",\"kind\":\"function\",\"align\":1,\"size\":0,\"live\":true,\"units\":[]}]"

def reports (out : String) : RunReport := { out, status := 0 }

def returns (vs : List String) (trace : List String) (memory := "\"escaped\":[],\"memory\":[]") : RunReport :=
  { out := "{\"kind\":\"return\",\"values\":[" ++ ",".intercalate (vs.map (s!"\"{·}\"")) ++
      "],\"trace\":[" ++ ",".intercalate trace ++ "]," ++ memory ++ ",\"choices\":0}", status := 0 }

def misfit (func why : String) : RunReport :=
  { err := s!"koan-ref: {func}: the world's script does not fit the run: {why}", status := 2 }

-- The keyed row answers both entries of the callee, and the ordered lines
-- answer its observable block in order.
#guard run "@entry" ("answer 19\n" ++ key ++ "\nanswer 23\n") ==
  returns ["23"] [step ioEvent (answer [value "i16" "19"]), step ioEvent (answer [value "i16" "23"])]
-- A block without `observable` and no keyed row fits no run.
#guard run "@entry" "answer 19\n" == misfit "@entry" "no keyed answer for unobservable assembly"
-- A `ub` line is the fault of a block that declares `may_ub`, with its event.
#guard run "@fault" "ub \"trap\"\n" == reports
  ("{\"kind\":\"ub\",\"reason\":\"trap\",\"trace\":[" ++ step trapEvent "{\"ub\":\"trap\"}" ++ "],\"choices\":0}")
-- Without `may_ub` the block cannot fault, and without `writes` it cannot store.
#guard run "@strict" "ub \"trap\"\n" ==
  misfit "@strict" "assembly answer violates its types, permissions or memory bounds"
#guard run "@strict" "answer\nstore 0 0 0x1\n" ==
  misfit "@strict" "assembly answer violates its types, permissions or memory bounds"
-- A `ub` line answers no external call, in a run that reaches no assembly too.
#guard run "@both" "ub \"no\"\n" == misfit "@both" "in the answer for @ext: a ub line answers only assembly"
#guard run "@call" "answer 5\n" == returns ["5"] [step extEvent (answer [value "i8" "5"])]
#guard run "@call" "ub \"no\"\n" == misfit "@call" "in the answer for @ext: a ub line answers only assembly"

/-! # Assembly inside a callback -/

-- The keyed row answers the block before the call and the block inside each
-- callback. The observable block inside a callback takes the line after its
-- request, and the block after the call takes the last line.
#guard run "@outer" (key ++ "\ncallback @cb 4\nanswer 19\nanswer\nanswer 23\n") ==
  returns ["23"] [sortStep [cbRequest "4" "19" "[[]]"], step ioEvent (answer [value "i16" "23"])] (fnMemory 7)
#guard run "@outer" (key ++ "\ncallback @cb 4\nanswer 19\ncallback @cb 5\nanswer 21\nanswer\nanswer 23\n") ==
  returns ["23"] [sortStep [cbRequest "4" "19" "[[]]", cbRequest "5" "21" "[[]]"],
    step ioEvent (answer [value "i16" "23"])] (fnMemory 7)
-- Without the keyed row the block before the call fits no run, and inside a
-- callback of an entry that reaches no assembly neither does the callback's.
#guard run "@outer" "callback @cb 4\nanswer 19\nanswer\nanswer 23\n" ==
  misfit "@outer" "no keyed answer for unobservable assembly"
#guard run "@call" "callback @cb 4\nanswer 19\nanswer 5\n" ==
  misfit "@call" "no keyed answer for unobservable assembly"
#guard run "@call" (key ++ "\ncallback @cb 4\nanswer 19\nanswer 5\n") == returns ["5"]
  ["{\"event\":" ++ extEvent ++ ",\"callbacks\":[" ++ cbRequest "4" "19" "[]" ++ "],\"answer\":" ++
    answer [value "i8" "5"] ++ "}"]
-- A callback names an exported function: `@nested` is private.
#guard run "@call" "callback @nested\nanswer 1\n" ==
  misfit "@call" "@nested is private and its address has not escaped"

/-! # A `ub` answer inside a callback -/

-- The fault ends the run inside the callback, which stays open.
#guard run "@faulting" "callback @trap 1\nub \"trap\"\n" == reports (
  "{\"kind\":\"ub\",\"reason\":\"trap\",\"trace\":[{\"event\":" ++ sortEvent ++ ",\"callbacks\":[" ++
  "{\"callee\":\"trap\",\"args\":[" ++ value "i8" "1" ++ "],\"actions\":[],\"trace\":[" ++
  step trapEvent "{\"ub\":\"trap\"}" ++ "]}]}],\"choices\":0}")
-- A line left after the fault does not fit the run.
#guard run "@faulting" "callback @trap 1\nub \"trap\"\nanswer\n" ==
  misfit "@faulting" "the run takes 2 responses, and the script answers 3"
-- Without `may_ub` the block inside the callback cannot fault either.
#guard run "@both" ("answer 3\n" ++ key ++ "\ncallback @cb 4\nub \"x\"\n") ==
  misfit "@both" "assembly answer violates its types, permissions or memory bounds"

/-! # Assembly beside a volatile access -/

-- The block and the volatile load take consecutive lines.
#guard run "@mixed" "answer\nanswer 9\n" == returns ["9"] [step nopEvent (answer []),
  step r#"{"kind":"volatile-load","memory":0,"location":"poison","type":"i8"}"# (answer [value "i8" "9"])]
#guard run "@mixed" "answer\n" == misfit "@mixed" "there is no answer for the volatile access"

/-! # A script read ahead of the run -/

-- Answers read ahead run on the same machine as their text.
#guard runBytes "asm.koan" program.toUTF8 defaultFuel "@strict" [] (.scripted []) .single
  (some [⟨[], []⟩]) == run "@strict" "answer\n"
#guard (run "@strict" "answer\n").status == 0
-- So do callback requests, whose assembly takes the following answers.
#guard runBytesWithWorld "asm.koan" program.toUTF8 defaultFuel "@faulting" [] (.scripted []) .single
  (some [⟨some "trap", ⟨["1"], []⟩⟩, ⟨none, ⟨[], []⟩⟩, ⟨none, ⟨[], []⟩⟩]) ==
  run "@faulting" "callback @trap 1\nanswer\nanswer\n"
#guard (run "@faulting" "callback @trap 1\nanswer\nanswer\n").status == 0
-- Such a script has no keyed rows.
#guard runBytesWithWorld "asm.koan" program.toUTF8 defaultFuel "@outer" [] (.scripted []) .single
  (some [⟨some "cb", ⟨["4"], []⟩⟩, ⟨none, ⟨["19"], []⟩⟩, ⟨none, ⟨[], []⟩⟩, ⟨none, ⟨["23"], []⟩⟩]) ==
  misfit "@outer" "no keyed answer for unobservable assembly"

/-! # Reading a world with assembly and callbacks -/

#guard (readWorld ("# keyed rows go anywhere\n" ++ key ++ "\nanswer 1\nub \"x\"")).toOption.map
  (fun w => (w.rows, w.keyed.length)) == some ([.answer ⟨["1"], []⟩, .fault "x"], 1)
#guard (readWorld "callback @cb 4\nfree 0\nanswer").toOption.map (·.rows) ==
  some [.callback ⟨some "cb", ⟨["4"], [.free 0]⟩⟩, .answer ⟨[], []⟩]
#guard (readWorld "ub trap").toOption.isNone
#guard (match readWorld "ub \"a\"\nfree 0" with | .error e => e | .ok _ => "") ==
  "line 2: a ub line has no actions of the world"
-- A malformed callback line is named by its own line number.
#guard (match readWorld "answer\nanswer\ncallback cb" with | .error e => e | .ok _ => "") ==
  "line 3: expected a callback symbol beginning with @"

/-- info: 'KoanRef.AsmCallbackCalls.entry_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KoanRef.AsmCallbackCalls.entry_admitted

end KoanTest.WorldAsm
