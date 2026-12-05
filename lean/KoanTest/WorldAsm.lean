import KoanRef.RunArgs

/-!
Tests of assembly in `koan-ref run --world` on `KoanRef.runBytesWithInput`
(`docs/decisions/koan-ref-run-end.md#assembly-responses`). A callee entered
twice consults the keyed row each time and consumes the next ordered line
at its observable block. A `ub` line ends the run at a block that declares
`may_ub`, and an answer that a block's effects do not allow fits no run.
-/

namespace KoanTest.WorldAsm

open Koan KoanRef

def program : String := "target \"host\"

extern @ext() -> i8 {
}

func @nested() -> i16 {
^entry:
  %x: i8 = asm \"host\" \"pure\" \"\" clobbers() effects() @0
  %y: i16 = asm \"host\" \"io\" \"\" clobbers() effects(observable) %x @0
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
  asm \"host\" \"trap\" \"\" clobbers() effects(observable, may_ub) @0
  ret @0
}

func @strict() {
^entry:
  asm \"host\" \"nop\" \"\" clobbers() effects(observable) @0
  ret @0
}

func @call() -> i8 {
^entry:
  %x: i8 = call @ext @0
  ret %x @0
}

func @mixed(%p: ptr) -> i8 {
^entry:
  asm \"host\" \"nop\" \"\" clobbers() effects(observable) @0
  %x: i8 = load nonatomic volatile %p @0
  ret %x @0
}

func @both() -> i8 {
^entry:
  %x: i8 = call @ext @0
  asm \"host\" \"nop\" \"\" clobbers() effects(observable) @0
  ret %x @0
}

locs {
  @0 = unknown
}
"

def key : String :=
  "key asm(\"host\", \"pure\", \"\", clobbers(), effects()) results(i8) args() reads() returned(values(7), actions())"

def run (func : String) (script : String) : RunReport :=
  runBytesWithInput "asm.koan" program.toUTF8 defaultFuel func [] (.scripted []) .single
    (some (.text "world" script))

/-- The event of the observable block of `@nested`, whose operand is the keyed 7. -/
def ioEvent : String :=
  "{\"kind\":\"asm\",\"target\":\"host\",\"template\":\"io\",\"constraints\":\"\"," ++
  "\"clobbers\":[],\"effects\":\"effects(observable)\",\"results\":[\"i16\"]," ++
  "\"args\":[{\"type\":\"i8\",\"value\":\"7\"}],\"reads\":[]}"

def trapEvent : String :=
  "{\"kind\":\"asm\",\"target\":\"host\",\"template\":\"trap\",\"constraints\":\"\"," ++
  "\"clobbers\":[],\"effects\":\"effects(observable, may_ub)\",\"results\":[],\"args\":[],\"reads\":[]}"

def answer (v : String) : String :=
  "{\"values\":[{\"type\":\"i16\",\"value\":\"" ++ v ++ "\"}],\"actions\":[]}"

def reports (out : String) : RunReport := { out, status := 0 }

def misfit (func why : String) : RunReport :=
  { err := s!"koan-ref: {func}: the world's script does not fit the run: {why}", status := 2 }

-- The keyed row answers both entries of the callee, and the ordered lines
-- answer its observable block in order.
#guard run "@entry" ("answer 19\n" ++ key ++ "\nanswer 23\n") == reports (
  "{\"kind\":\"return\",\"values\":[\"23\"],\"trace\":[{\"event\":" ++ ioEvent ++ ",\"answer\":" ++ answer "19" ++ "}," ++
  "{\"event\":" ++ ioEvent ++ ",\"answer\":" ++ answer "23" ++ "}],\"escaped\":[],\"memory\":[],\"choices\":0}")
-- A block without `observable` and no keyed row fits no run.
#guard run "@entry" "answer 19\n" == misfit "@entry" "no keyed answer for unobservable assembly"
-- A `ub` line is the fault of a block that declares `may_ub`, with its event.
#guard run "@fault" "ub \"trap\"\n" == reports (
  "{\"kind\":\"ub\",\"reason\":\"trap\",\"trace\":[{\"event\":" ++ trapEvent ++ ",\"answer\":{\"ub\":\"trap\"}}]," ++
  "\"choices\":0}")
-- Without `may_ub` the block cannot fault, and without `writes` it cannot store.
#guard run "@strict" "ub \"trap\"\n" ==
  misfit "@strict" "assembly answer violates its types, permissions or memory bounds"
#guard run "@strict" "answer\nstore 0 0 0x1\n" ==
  misfit "@strict" "assembly answer violates its types, permissions or memory bounds"
-- A `ub` line answers no external call.
#guard run "@both" "ub \"no\"\n" == misfit "@both" "in the answer for @ext: a ub line answers only assembly"

/-! # Which machine runs an entry -/

-- An entry that reaches no assembly runs on the callback machine, also in a
-- module with assembly, and its script reads no `ub` line.
#guard run "@call" "answer 5\n" == reports (
  "{\"kind\":\"return\",\"values\":[\"5\"],\"trace\":[{\"event\":{\"kind\":\"call\",\"callee\":\"ext\"," ++
  "\"args\":[],\"seen\":[]},\"answer\":{\"values\":[{\"type\":\"i8\",\"value\":\"5\"}],\"actions\":[]}}]," ++
  "\"escaped\":[],\"memory\":[],\"choices\":0}")
#guard run "@call" "ub \"no\"\n" ==
  { err := "koan-ref: world: line 1: ub \"no\" is not an answer, a callback or an action of the world", status := 2 }
-- An entry that reaches assembly reads no `callback` line (#197).
#guard run "@both" "callback @call\n" ==
  { err := "koan-ref: world: line 1: a run that reaches inline assembly takes no callback yet (#197)", status := 2 }

-- A callback whose function reaches assembly is refused too (#197).
#guard run "@call" "callback @nested\nanswer 1\n" == { err := "koan-ref: @call: the callback to " ++
  "@nested reaches inline assembly, which a callback does not run yet (#197)", status := 2 }
-- A script read ahead of the run takes the same machine as its text.
#guard runBytes "asm.koan" program.toUTF8 defaultFuel "@strict" [] (.scripted []) .single
  (some [⟨[], []⟩]) == run "@strict" "answer\n"
#guard (runBytes "asm.koan" program.toUTF8 defaultFuel "@strict" [] (.scripted []) .single
  (some [⟨[], []⟩])).status == 0
#guard runBytesWithWorld "asm.koan" program.toUTF8 defaultFuel "@strict" [] (.scripted []) .single
  (some [⟨some "call", ⟨[], []⟩⟩]) == { err := "koan-ref: @strict: a run that reaches inline " ++
  "assembly takes no callback yet (#197)", status := 2 }

-- The assembly machine selects no volatile access, so an entry that reaches
-- both is refused rather than given the access's stand-in (#197).
#guard runBytesWithInput "asm.koan" program.toUTF8 defaultFuel "@mixed" ["poison"] (.scripted [])
  .single (some (.text "world" "answer\nanswer 1\n")) == { err := "koan-ref: @mixed: a run that " ++
  "reaches both inline assembly and a volatile access does not run yet (#197)", status := 2 }
#guard runBytes "asm.koan" program.toUTF8 defaultFuel "@mixed" ["poison"] (.scripted []) .single
  (some []) == { err := "koan-ref: @mixed: a run that reaches both inline assembly and a volatile " ++
  "access does not run yet (#197)", status := 2 }

/-! # Reading a world with assembly -/

#guard (readWorld ("# keyed rows go anywhere\n" ++ key ++ "\nanswer 1\nub \"x\"")).toOption.map
  (fun w => (w.rows, w.keyed.length)) == some ([.answer ⟨["1"], []⟩, .fault "x"], 1)
#guard (readWorld "ub trap").toOption.isNone
#guard readWorld "ub \"a\"\nfree 0" |>.toOption |>.isNone
#guard (match readWorld "ub \"a\"\nfree 0" with | .error e => e | .ok _ => "") ==
  "line 2: a ub line has no actions of the world"

/-- info: 'Koan.Gpu.worldAsmTree_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Koan.Gpu.worldAsmTree_admitted

end KoanTest.WorldAsm
