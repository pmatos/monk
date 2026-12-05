import KoanRef.RunArgs

/-! A choice may enter a local function before handing the same stack allocation
to the world. The continuation must keep the updated memory and consume the answer
once on each branch. A separate declaration returns two independently typed pointer
values, including a signed offset into an allocation created by its answer. -/

namespace KoanTest.ScriptedCalls

open Koan KoanRef

def program : String := "extern @touch(%p: ptr) {
}
extern @pair() -> ptr, ptr {
}
func @nested(%p: ptr) {
^entry:
  call @touch %p @0
  ret @0
}
func @main(%p: i1) -> i8 {
^entry:
  %a: ptr = alloca stack i8 @0
  %c: i1 = freeze %p @0
  cond_br %c, ^yes, ^no @0
^yes:
  call @nested %a @0
  br ^end @0
^no:
  call @touch %a @0
  br ^end @0
^end:
  %v: i8 = load nonatomic %a @0
  ret %v @0
}
func @pairCaller() -> ptr, ptr {
^entry:
  %a: ptr, %b: ptr = call @pair @0
  ret %a, %b @0
}
locs {
  @0 = unknown
}
"

def observe (name : String) (args : List String) (mode : Mode) (world : List WorldAnswer) :=
  runBytes "scripted.koan" program.toUTF8 defaultFuel name args mode .single (some world)

def touch : WorldAnswer := ⟨[], [.store 0 0 [.bits 7]]⟩

-- The three definitions and two declarations take IDs 0 through 4.
-- A different call stack on each branch leads to the same visible return.
#guard (observe "@main" ["poison"] (.exhaustive 1) [touch]).out ==
  "{\"kind\":\"outcomes\",\"choices\":1,\"outcomes\":[{\"kind\":\"return\",\"values\":[\"7\"],\"trace\":[{\"event\":{\"kind\":\"call\",\"callee\":\"touch\",\"args\":[{\"type\":\"ptr\",\"value\":\"ptr(0, 0)\"}],\"seen\":[[\"poison\"]]},\"answer\":{\"values\":[],\"actions\":[{\"kind\":\"store\",\"handle\":0,\"offset\":0,\"units\":[\"0x7\"]}]}}],\"escaped\":[{\"memory\":0,\"alloc\":5}],\"memory\":[{\"memory\":0,\"alloc\":5,\"kind\":\"stack\",\"align\":1,\"size\":1,\"live\":false}]}]}"

def pair : WorldAnswer := ⟨["ptr(0,", "-7)", "ptr(none,", "5)"], [.alloc 0 1 0]⟩

#guard (observe "@pairCaller" [] (.scripted []) [pair]).out ==
  "{\"kind\":\"return\",\"values\":[\"ptr(5, -7)\",\"ptr(none, 5)\"],\"trace\":[{\"event\":{\"kind\":\"call\",\"callee\":\"pair\",\"args\":[],\"seen\":[]},\"answer\":{\"values\":[{\"type\":\"ptr\",\"value\":\"ptr(0, -7)\"},{\"type\":\"ptr\",\"value\":\"ptr(none, 5)\"}],\"actions\":[{\"kind\":\"alloc\",\"memory\":0,\"size\":1,\"align\":1}]}}],\"escaped\":[{\"memory\":0,\"alloc\":5}],\"memory\":[{\"memory\":0,\"alloc\":5,\"kind\":\"heap\",\"align\":1,\"size\":1,\"live\":true,\"units\":[\"poison\"]}],\"choices\":0}"

/--
info: 'Koan.Gpu.worldTree_admitted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Koan.Gpu.worldTree_admitted

/--
info: 'KoanRef.worldTree_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms KoanRef.worldTree_eq

end KoanTest.ScriptedCalls
