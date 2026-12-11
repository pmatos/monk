import KoanRef.AsmCallbackRun
import KoanRef.AsmCallbackWords

/-!
Tests of the callback machine with assembly (`KoanRef.AsmCallbackCalls`),
called directly with words and a keyed table. Assembly inside a callback
takes its keyed row from the same table as the blocks around the callback,
and its observable block takes the next ordered word from the same cursor
as the callback requests. Assembly runs beside a volatile access, inside a
callback and outside it. A `ub` word is the fault of a block inside a
callback, which stays open. A missing keyed row fits no run, inside a
callback too.
-/

namespace KoanTest.AsmCallbacks

open Koan KoanRef

local instance : Gpu.WorkItem := .single

def program : String := r#"target "host"

extern @sort(%cb: ptr) {
}

func @cmp(%x: i8) -> i16 {
^entry:
  %k: i8 = asm "host" "pure" "" clobbers() effects() @0
  %y: i16 = asm "host" "io" "" clobbers() effects(observable) %k @0
  ret %y @0
}

func @main() -> i16 {
^entry:
  %k: i8 = asm "host" "pure" "" clobbers() effects() @0
  %cmp: ptr = funcaddr @cmp @0
  call @sort %cmp @0
  %y: i16 = asm "host" "io" "" clobbers() effects(observable) %k @0
  ret %y @0
}

func @mixed() -> i8 {
^entry:
  %p: ptr = alloca stack i8 @0
  asm "host" "nop" "" clobbers() effects(observable) @0
  %x: i8 = load nonatomic volatile %p @0
  ret %x @0
}

func @probe(%x: i8) -> i8 {
^entry:
  %p: ptr = alloca stack i8 @0
  store nonatomic volatile %x, %p @0
  asm "host" "nop" "" clobbers() effects(observable) @0
  %v: i8 = load nonatomic volatile %p @0
  ret %v @0
}

func @nested() -> i8 {
^entry:
  %cb: ptr = funcaddr @probe @0
  call @sort %cb @0
  %p: ptr = alloca stack i8 @0
  %v: i8 = load nonatomic volatile %p @0
  ret %v @0
}

func @trap(%x: i8) {
^entry:
  asm "host" "trap" "" clobbers() effects(observable, may_ub) @0
  ret @0
}

func @faulting() {
^entry:
  %cb: ptr = funcaddr @trap @0
  call @sort %cb @0
  ret @0
}

func @inner() {
^entry:
  %cb: ptr = funcaddr @cmp @0
  call @sort %cb @0
  ret @0
}

locs {
  @0 = unknown
}
"#

def key : String :=
  r#"key asm("host", "pure", "", clobbers(), effects()) results(i8) args() reads() returned(values(7), actions())"#

/-- The words that a callback script spells, each a response. -/
def responses (text : String) : List AsmCallbackCalls.Word :=
  match CallbackCalls.read text with
  | .ok raws => raws.map .response
  | .error _ => []

/-- The path of a tree that takes the first choice at every choice. -/
def leaf {ε α : Type} : ChoiceTree ε α → Option α
  | .pure a => some a
  | .choose _ _ k => leaf (k 0)
  | _ => none

def values (vs : List (DVal CoreDialect)) : String := " ".intercalate (vs.map valueText)

def phaseText (p : Gpu.AsmCallback.Phases) : String :=
  let event := match p.event with
    | .inl (.call g _ _) => s!"call {g}"
    | .inl (.asm r) => s!"asm {r.block.template}({values r.args})"
    | .inl (.volatileLoad ..) => "volatile-load"
    | .inl (.volatileStore _ _ v) => s!"volatile-store {valueText v}"
    | .inr r => s!"returned {values (r.values.map Gpu.coreVal)}"
  let answer := match p.answer with
    | .inl (.returned (vs, _)) => s!"[{values vs}]"
    | .inl (.ub r) => s!"ub {r}"
    | .inr req => s!"callback {req.name}({values (req.values.map Gpu.coreVal)})"
  event ++ " -> " ++ answer

/-- How a path ends, whether its trace projects to nested callbacks, and its phases in order. -/
def summary {mod : Module CoreGpu} : Gpu.WorldPath Gpu.AsmCallback.Phases (Gpu.RunEnd mod) → String
  | .misfit why => s!"misfit: {why}"
  | .done how tr =>
    let ending := match how with
      | .ok (.ret e) => s!"return [{values (e.vals.map Gpu.coreVal)}]"
      | .ok (.ub r) => s!"ub {r}"
      | .ok .fuelExhausted => "fuel exhausted"
      | .error _ => "stuck"
    let nesting := if (CallbackTrace.project tr).isSome then "" else " (no projection)"
    ending ++ nesting ++ "; " ++ "; ".intercalate (tr.map phaseText)

def run (func : String) (script : List AsmCallbackCalls.Word) (keys : String := "") (fuel : Nat := 100) :
    String := Id.run do
  let .ok m := parseBytes (d := CoreGpu) program.toUTF8 | return "fixture parse failed"
  let some (mod, f) := findFunc m func | return "fixture lacks the function"
  let .ok argv := readGpuArgs (f.params.map (·.2)) [] | return "fixture expects arguments"
  let .ok (keyed, _) := AsmKeyInput.split keys | return "keys do not read"
  let tree := AsmCallbackCalls.entry AsmCallbackCalls.reader AsmCallbackCalls.readAsm (.ofTable keyed) mod
    ⟨fun _ => false, fun _ => false⟩ f argv fuel script
  return (leaf tree).elim "no path" summary

/-! # Assembly inside a callback -/

-- The keyed row answers the block before the callback and the block inside
-- it. The observable block inside the callback takes the word after the
-- callback request, and the block after the call takes the last word.
#guard run "@main" (responses "callback @cmp 4\nanswer 19\nanswer\nanswer 23") key ==
  "return [23]; call sort -> callback cmp(4); asm io(7) -> [19]; returned 19 -> []; asm io(7) -> [23]"
-- The callback can be requested twice, and each entry consults the same row.
#guard run "@main" (responses "callback @cmp 4\nanswer 19\ncallback @cmp 5\nanswer 21\nanswer\nanswer 23") key ==
  "return [23]; call sort -> callback cmp(4); asm io(7) -> [19]; returned 19 -> callback cmp(5); " ++
    "asm io(7) -> [21]; returned 21 -> []; asm io(7) -> [23]"
-- A run stopped by its budget inside the callback keeps its open prefix.
#guard run "@main" (responses "callback @cmp 4") key (fuel := 4) ==
  "fuel exhausted; call sort -> callback cmp(4)"

/-! # Assembly beside a volatile access -/

#guard run "@mixed" (responses "answer\nanswer 9") ==
  "return [9]; asm nop() -> []; volatile-load -> [9]"
-- Inside a callback a volatile store, an observable block and a volatile load
-- take consecutive words, and the load after the call takes the last one.
#guard run "@nested" (responses "callback @probe 4\nanswer\nanswer\nanswer 7\nanswer\nanswer 9") ==
  "return [9]; call sort -> callback probe(4); volatile-store 4 -> []; asm nop() -> []; volatile-load -> [7]; " ++
    "returned 7 -> []; volatile-load -> [9]"
-- A callback request does not answer the block, nor the volatile access.
#guard run "@mixed" (responses "callback @probe 1") == "misfit: a callback to @probe answers no assembly"
#guard run "@mixed" (responses "answer\ncallback @probe 1") ==
  "misfit: in the volatile answer: a volatile access cannot call back @probe"
-- A `ub` word answers no volatile access.
#guard run "@mixed" (responses "answer" ++ [.fault "no"]) ==
  "misfit: in the volatile answer: a ub line answers only assembly"

/-! # A `ub` answer from assembly inside a callback -/

-- The fault ends the run inside the callback, which stays open.
#guard run "@faulting" (responses "callback @trap 1" ++ [.fault "trap"]) ==
  "ub trap; call sort -> callback trap(1); asm trap() -> ub trap"
-- A `ub` word answers no external call.
#guard run "@faulting" [.fault "no"] == "misfit: in the answer for @sort: a ub line answers only assembly"
-- A word left after the fault does not fit the run.
#guard run "@faulting" (responses "callback @trap 1" ++ [.fault "trap"] ++ responses "answer") ==
  "misfit: the run takes 2 responses, and the script answers 3"

/-! # A missing keyed row -/

#guard run "@main" (responses "callback @cmp 4\nanswer 19\nanswer\nanswer 23") ==
  "misfit: no keyed answer for unobservable assembly"
-- Inside a callback too, after the callback request has been read.
#guard run "@inner" (responses "callback @cmp 4\nanswer 19\nanswer") ==
  "misfit: no keyed answer for unobservable assembly"
#guard run "@inner" (responses "callback @cmp 4\nanswer 19\nanswer") key ==
  "return []; call sort -> callback cmp(4); asm io(7) -> [19]; returned 19 -> []"

end KoanTest.AsmCallbacks
