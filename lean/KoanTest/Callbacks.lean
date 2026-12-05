import KoanRef.RunWorld

/-! A callback can mutate its module's private global, call a declaration,
and return to the same external invocation. A pointer to a newly granted
allocation can be passed back into the module immediately. -/

namespace KoanTest.Callbacks

open Koan KoanRef

def program := "global @calls() size(4) align(4) {
}
extern @sort(%cb: ptr) {
}
extern @audit() {
}
func @cmp(%x: i32) -> i32 {
^entry:
  call @audit @0
  %p: ptr = globaladdr @calls @0
  %v: i32 = load nonatomic %p @0
  %one: i32 = const 1 @0
  %n: i32 = add %v, %one @0
  store nonatomic %n, %p @0
  ret %x @0
}
func @main() -> i32 {
^entry:
  %cmp: ptr = funcaddr @cmp @0
  call @sort %cmp @0
  %p: ptr = globaladdr @calls @0
  %end: i32 = load nonatomic %p @0
  ret %end @0
}
locs {
  @0 = unknown
}
"

def grant := "extern @sort(%cb: ptr) {
}
func @probe(%q: ptr) -> i8 {
^entry:
  %v: i8 = load nonatomic %q @0
  ret %v @0
}
func @main() {
^entry:
  %cb: ptr = funcaddr @probe @0
  call @sort %cb @0
  ret @0
}
locs {
  @0 = unknown
}
"

def replay [Gpu.WorkItem] (text script : String) (fuel : Nat := 100) (marked : Bool := false)
    (exported : List String := []) (mode : Mode := .scripted []) : RunReport := Id.run do
  let .ok m := parseBytes (d := CoreGpu) text.toUTF8 | return {status := 1, err := "fixture parse failed"}
  let some (mod,f) := findFunc m "@main" | return {status := 1, err := "fixture lacks main"}
  let .ok argv := readGpuArgs (f.params.map (·.2)) [] | return {status := 1, err := "fixture expects arguments"}
  let .ok words := CallbackCalls.read script | return {status := 2, err := "script syntax"}
  return CallbackCalls.run mod ⟨fun f => exported.contains f.name, fun e => marked && e.name == "sort"⟩
    f argv fuel words mode "@main"

local instance : Gpu.WorkItem := .single

def twice := "callback @cmp 4\nanswer\ncallback @cmp 5\nanswer\nanswer"
def throughAudit := "callback @cmp 4\nanswer"
-- @probe and @main take ids 0 and 1, @sort 2, so the world's
-- allocation is 3.
def fresh := "callback @probe ptr(1, 0)\nalloc 0 1 0\nstore 1 0 0x7f\nanswer"

#guard (replay program twice).out ==
  r##"{"kind":"return","values":["2"],"trace":[{"event":{"kind":"call","callee":"sort","args":[{"type":"ptr","value":"ptr(0, 0)"}],"seen":[[]]},"callbacks":[{"callee":"cmp","args":[{"type":"i32","value":"4"}],"actions":[],"trace":[{"event":{"kind":"call","callee":"audit","args":[],"seen":[[]]},"answer":{"values":[],"actions":[]}}],"returned":{"values":[{"type":"i32","value":"4"}],"seen":[[]]}},{"callee":"cmp","args":[{"type":"i32","value":"5"}],"actions":[],"trace":[{"event":{"kind":"call","callee":"audit","args":[],"seen":[[]]},"answer":{"values":[],"actions":[]}}],"returned":{"values":[{"type":"i32","value":"5"}],"seen":[[]]}}],"answer":{"values":[],"actions":[]}}],"escaped":[{"memory":0,"alloc":1}],"memory":[{"memory":0,"alloc":1,"kind":"function","align":1,"size":0,"live":true,"units":[]}],"choices":0}"##

#guard (replay program throughAudit (fuel := 5)).out ==
  r##"{"kind":"fuel-exhausted","trace":[{"event":{"kind":"call","callee":"sort","args":[{"type":"ptr","value":"ptr(0, 0)"}],"seen":[[]]},"callbacks":[{"callee":"cmp","args":[{"type":"i32","value":"4"}],"actions":[],"trace":[{"event":{"kind":"call","callee":"audit","args":[],"seen":[[]]},"answer":{"values":[],"actions":[]}}]}]}],"choices":0}"##

#guard (replay program "callback @cmp 4" (marked := true)).out ==
  r##"{"kind":"ub","reason":"external declaration @sort promised nocallback","trace":[{"event":{"kind":"call","callee":"sort","args":[{"type":"ptr","value":"ptr(0, 0)"}],"seen":[[]]},"callbacks":[{"callee":"cmp","args":[{"type":"i32","value":"4"}],"actions":[],"trace":[]}]}],"choices":0}"##

#guard (replay grant fresh).out ==
  r##"{"kind":"return","values":[],"trace":[{"event":{"kind":"call","callee":"sort","args":[{"type":"ptr","value":"ptr(0, 0)"}],"seen":[[]]},"callbacks":[{"callee":"probe","args":[{"type":"ptr","value":"ptr(1, 0)"}],"actions":[{"kind":"alloc","memory":0,"size":1,"align":1},{"kind":"store","handle":1,"offset":0,"units":["0x7f"]}],"trace":[],"returned":{"values":[{"type":"i8","value":"127"}],"seen":[[],["0x7f"]]}}],"answer":{"values":[],"actions":[]}}],"escaped":[{"memory":0,"alloc":0},{"memory":0,"alloc":3}],"memory":[{"memory":0,"alloc":0,"kind":"function","align":1,"size":0,"live":true,"units":[]},{"memory":0,"alloc":3,"kind":"heap","align":1,"size":1,"live":true,"units":["0x7f"]}],"choices":0}"##

#guard (replay program twice (mode := .sampled 1)).out.contains r#""values":["2"]"#
#guard (replay program twice (mode := .exhaustive 8)).out.contains r#""callee":"audit""#
#guard (replay program twice (mode := .exhaustiveNaN 8 [1])).out.contains r#""callee":"audit""#
#guard (replay grant "callback @probe ptr(none, 0)\nanswer").err.contains "invalid argument, handle or action"
#guard (replay grant "callback @probe ptr(8, 0)\nanswer").status == 2
#guard (replay grant "callback @probe ptr(1, 0)\nalloc 7 1 0\nanswer").status == 2
#guard (replay program "callback @missing 4").err.contains "@missing is not a function"
#guard (replay program "callback @cmp").status == 2
#guard (replay program "callback @main").err.contains "private and its address has not escaped"
#guard (replay program "callback @main\nanswer\nanswer" (exported := ["main"])).status == 0
#guard (replay program "callback @cmp 4\nanswer\nanswer 2").status == 2
#guard (replay (program.replace "ret %x @0" "unreachable @0") throughAudit).out.contains r#""kind":"ub""#
#guard !((replay (program.replace "ret %x @0" "unreachable @0") throughAudit).out.contains "returned")
#guard (CallbackCalls.read "callback @\"a b\" 4\nanswer").toOption.map (·.head?.bind (·.target)) == some (some "a b")
#guard (CallbackCalls.read "callback @42 4").isOk == false

end KoanTest.Callbacks
