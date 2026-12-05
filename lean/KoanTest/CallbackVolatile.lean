import KoanTest.Callbacks

/-! A volatile access inside a callback reads a plain answer from the same
script as the calls around it, and its event stays inside that callback's
trace. A word that names a callback does not answer a volatile access. -/

namespace KoanTest.CallbackVolatile

open Koan KoanRef KoanTest.Callbacks

local instance : Gpu.WorkItem := .single

private def program := "extern @sort(%cb: ptr) {
}
func @cmp(%x: i8) -> i8 {
^entry:
  %p: ptr = alloca stack i8 @0
  store nonatomic volatile %x, %p @0
  %v: i8 = load nonatomic volatile %p @0
  ret %v @0
}
func @main() -> i8 {
^entry:
  %cmp: ptr = funcaddr @cmp @0
  call @sort %cmp @0
  %q: ptr = alloca stack i8 @0
  %v: i8 = load nonatomic volatile %q @0
  ret %v @0
}
locs {
  @0 = unknown
}
"

#guard (replay program "callback @cmp 4\nanswer\nanswer 7\nanswer\nanswer 9").out ==
  r##"{"kind":"return","values":["9"],"trace":[{"event":{"kind":"call","callee":"sort","args":[{"type":"ptr","value":"ptr(0, 0)"}],"seen":[[]]},"callbacks":[{"callee":"cmp","args":[{"type":"i8","value":"4"}],"actions":[],"trace":[{"event":{"kind":"volatile-store","memory":0,"location":"poison","value":{"type":"i8","value":"4"}},"answer":{"values":[],"actions":[]}},{"event":{"kind":"volatile-load","memory":0,"location":"poison","type":"i8"},"answer":{"values":[{"type":"i8","value":"7"}],"actions":[]}}],"returned":{"values":[{"type":"i8","value":"7"}],"seen":[[]]}}],"answer":{"values":[],"actions":[]}},{"event":{"kind":"volatile-load","memory":0,"location":"poison","type":"i8"},"answer":{"values":[{"type":"i8","value":"9"}],"actions":[]}}],"escaped":[{"memory":0,"alloc":0}],"memory":[{"memory":0,"alloc":0,"kind":"function","align":1,"size":0,"live":true,"units":[]}],"choices":0}"##
#guard (replay program "callback @cmp 4\ncallback @cmp 5").err.contains "a volatile access cannot call back @cmp"
#guard (replay program "callback @cmp 4\ncallback @cmp 5").status == 2
#guard (replay program "callback @cmp 4\nanswer\nanswer 7\nanswer").err.contains "there is no answer for the volatile access"
#guard (replay program "callback @cmp 4\nanswer\nanswer 7\nanswer\nanswer 9" (mode := .exhaustive 8)).out.contains r#""volatile-load""#

/- An access fault is UB before any answer: the callback stays open with
an empty nested trace, and the unread word is left over. -/
private def faulting := "extern @sort(%cb: ptr) {
}
func @wide(%x: i8) -> i64 {
^entry:
  %p: ptr = alloca stack i8 @0
  %v: i64 = load nonatomic volatile %p @0
  ret %v @0
}
func @main() {
^entry:
  %cb: ptr = funcaddr @wide @0
  call @sort %cb @0
  ret @0
}
locs {
  @0 = unknown
}
"

#guard (replay faulting "callback @wide 4").out ==
  r##"{"kind":"ub","reason":"an access out of bounds","trace":[{"event":{"kind":"call","callee":"sort","args":[{"type":"ptr","value":"ptr(0, 0)"}],"seen":[[]]},"callbacks":[{"callee":"wide","args":[{"type":"i8","value":"4"}],"actions":[],"trace":[]}]}],"choices":0}"##
#guard (replay faulting "callback @wide 4\nanswer 9").err.contains "the run takes 1 response, and the script answers 2"
#guard (replay program "callback @cmp 4\nanswer\nalloc 0 1 0\nanswer 7\nanswer\nanswer 9").err.contains
  "the volatile access rejects this reply or its actions"

end KoanTest.CallbackVolatile
