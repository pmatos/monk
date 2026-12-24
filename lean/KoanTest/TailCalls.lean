import KoanTest.Calls
import KoanTest.ValidateOps

/-!
Tests of the core's `tail_call` and `tail_call_indirect` (#54,
ADR-2026-11-09-1553): their text, their validation and their runs on
`KoanRef.runBytes`, which computes what `koan-ref run` writes. A tail call
ends its block and runs its callee in its caller's place, so a chain of
them keeps the depth of its first caller: a tail recursion 10,000 levels
deep returns, as does one under a `call`, two functions that tail-call each
other, and a tail call through a function's address. A direct tail call
names a function of the module with the caller's result types and takes
its parameter types; validation rejects one to a declaration, to a
function of other result or parameter types, or to no function, and each
rejected module has an accepted neighbour. A tail call whose callee is
picked at run time is UB when the pick is a declaration or a function of
other types (the human's ruling of 2026-12-05 on #54, Q3).
-/

namespace KoanTest.TailCalls

open Koan KoanRef

/-- `@sum` adds `%n`, `%n - 1`, …, `1` to `%acc` by a tail call a level. -/
def sumSource : String := "func @sum(%n: i64, %acc: i64) -> i64 {
^entry:
  %zero: i64 = const 0 @0
  %done: i1 = icmp eq %n, %zero @0
  cond_br %done, ^base, ^rec @0
^base:
  ret %acc @0
^rec:
  %one: i64 = const 1 @0
  %m: i64 = sub %n, %one @0
  %a: i64 = add %acc, %n @0
  tail_call @sum %m, %a @0
}
"

/-- `@sum`'s module. -/
def sumText : String := withFuncs [sumSource]

/-! # The text -/

#guard roundTrips sumText
#guard roundTrips (withFuncs [sumSource, "func @ind(%p: ptr, %n: i64) -> i64 {
^entry:
  %zero: i64 = const 0 @0
  tail_call_indirect params(i64, i64) %p, %n, %zero @0
}
"])

/-! # Runs -/

#guard valid sumText
#guard runValid sumText "@sum" ["0", "5"] == returns ["5"]
#guard runValid sumText "@sum" ["4", "0"] == returns ["10"]
-- Each level above the last takes seven steps, the last four: the tail
-- call is one step, and the callee's ops run on the caller's budget.
#guard runValid sumText "@sum" ["4", "0"] (fuel := 32) == returns ["10"]
#guard runValid sumText "@sum" ["4", "0"] (fuel := 31) == exhausted
-- A tail recursion 10,000 levels deep returns.
#guard runValid sumText "@sum" ["10000", "0"] (fuel := 70004) == returns ["50005000"]
#guard runValid sumText "@sum" ["10000", "0"] (fuel := 70003) == exhausted

/-- `@outer` calls `@sum`, whose tail recursion runs under that call, and
doubles its result. -/
def outerText : String := withFuncs [sumSource, "func @outer(%n: i64) -> i64 {
^entry:
  %zero: i64 = const 0 @0
  %s: i64 = call @sum %n, %zero @0
  %d: i64 = add %s, %s @0
  ret %d @0
}
"]

#guard valid outerText
#guard runValid outerText "@outer" ["10000"] (fuel := 80000) == returns ["100010000"]

/-- `@even` and `@odd` tail-call each other down to zero. -/
def tailParity (name other base : String) : String :=
  "func @" ++ name ++ "(%n: i32) -> i1 {
^entry:
  %zero: i32 = const 0 @0
  %done: i1 = icmp eq %n, %zero @0
  cond_br %done, ^base, ^rec @0
^base:
  %b: i1 = const " ++ base ++ " @0
  ret %b @0
^rec:
  %one: i32 = const 1 @0
  %m: i32 = sub %n, %one @0
  tail_call @" ++ other ++ " %m @0
}
"

/-- The two functions of `tailParity`. -/
def tailParityText : String :=
  withFuncs [tailParity "even" "odd" "true", tailParity "odd" "even" "false"]

#guard valid tailParityText
#guard runValid tailParityText "@even" ["10000"] (fuel := 70000) == returns ["true"]
#guard runValid tailParityText "@odd" ["9999"] (fuel := 70000) == returns ["true"]
#guard runValid tailParityText "@even" ["7"] == returns ["false"]

/-! # A tail call whose callee is picked -/

/-- `@pick` tail-calls, through its address, `@sum` when `%which` is `0`,
`@wide`, whose result type is `i32`, when it is `1`, and the declaration
`@ext` otherwise. -/
def pickText : String :=
  "extern @ext(%a: i64, %b: i64) -> i64 {\n}\n\n" ++ withFuncs [sumSource,
    "func @wide(%a: i64, %b: i64) -> i32 {
^entry:
  %c: i32 = const 1 @0
  ret %c @0
}
", "func @pick(%n: i64, %which: i64) -> i64 {
^entry:
  %zero: i64 = const 0 @0
  %one: i64 = const 1 @0
  %isSum: i1 = icmp eq %which, %zero @0
  cond_br %isSum, ^sum, ^other @0
^sum:
  %s: ptr = funcaddr @sum @0
  tail_call_indirect params(i64, i64) %s, %n, %zero @0
^other:
  %isWide: i1 = icmp eq %which, %one @0
  cond_br %isWide, ^wide, ^ext @0
^wide:
  %w: ptr = funcaddr @wide @0
  tail_call_indirect params(i64, i64) %w, %n, %zero @0
^ext:
  %e: ptr = funcaddr @ext @0
  tail_call_indirect params(i64, i64) %e, %n, %zero @0
}
"]

#guard valid pickText
#guard runValid pickText "@pick" ["10000", "0"] (fuel := 80000) == returns ["50005000"]
-- A function of other result types and a declaration are UB to pick.
#guard runValid pickText "@pick" ["3", "1"] == ubFor "indirect call signature mismatch"
#guard runValid pickText "@pick" ["3", "2"] == ubFor "indirect call signature mismatch"

/-! # Validation -/

/-- A module of `@sum`, `@wide`, the declaration `@ext` and `@f`, whose
entry block computes `%n` and `%z` and ends with `term`. -/
def tailTo (term : String) (result : String := "i64") : String :=
  "extern @ext(%a: i64, %b: i64) -> i64 {\n}\n\n" ++ withFuncs [sumSource,
    "func @wide(%a: i64, %b: i64) -> i32 {
^entry:
  %c: i32 = const 1 @0
  ret %c @0
}
", "func @f(%n: i64, %x: i32) -> " ++ result ++ " {
^entry:
  %z: i64 = const 0 @0
  " ++ term ++ " @0
}
"]

-- A tail call to a function of the caller's result types, on its
-- parameter types, is valid.
#guard valid (tailTo "tail_call @sum %n, %z")
#guard valid (tailTo "tail_call @wide %n, %z" "i32")
-- One to a declaration, or to no function, is not.
#guard !valid (tailTo "tail_call @ext %n, %z")
#guard !valid (tailTo "tail_call @none %n, %z")
-- Nor is one to a function of other result types.
#guard !valid (tailTo "tail_call @wide %n, %z")
#guard !valid (tailTo "tail_call @sum %n, %z" "i32")
-- Nor one on other parameter types, or on too few operands.
#guard !valid (tailTo "tail_call @sum %n, %x")
#guard !valid (tailTo "tail_call @sum %n")
-- The indirect form takes the parameter types it names, after a pointer
-- of memory 0.
#guard valid (tailTo "%p: ptr = funcaddr @sum @0\n  tail_call_indirect params(i64, i64) %p, %n, %z")
#guard !valid (tailTo "%p: ptr = funcaddr @sum @0\n  tail_call_indirect params(i64, i32) %p, %n, %z")
#guard !valid (tailTo "tail_call_indirect params(i64) %n, %z")
-- A tail call ends its block.
#guard !valid (tailTo "tail_call @sum %n, %z @0\n  ret %z")
#guard valid (tailTo "ret %z")

/-! # The rules of the human's rulings of 2026-12-05 -/

/-- `@sum` and the functions after it. -/
def sumAnd (rest : String) : String := withFuncs [sumSource, rest]

-- Q1 A: a pointer derived from the function's own allocation may not
-- escape. A store into the allocation is not an escape, and its neighbour
-- below is valid.
#guard valid (sumAnd "func @keep(%n: i64) -> i64 {
^entry:
  %p: ptr = alloca stack i64 @0
  %z: i64 = const 0 @0
  store nonatomic %z, %p @0
  tail_call @sum %n, %n @0
}
")
#guard !valid (sumAnd "func @sink(%p: ptr) {
^entry:
  ret @0
}

func @leak(%n: i64) -> i64 {
^entry:
  %p: ptr = alloca stack i64 @0
  call @sink %p @0
  tail_call @sum %n, %n @0
}
")
#guard !valid (sumAnd "func @leak(%n: i64) -> i64 {
^entry:
  %p: ptr = alloca stack i64 @0
  %slot: ptr = alloca stack ptr @0
  store nonatomic %p, %slot @0
  tail_call @sum %n, %n @0
}
")
#guard !valid (sumAnd "func @leak(%n: i64) -> i64 {
^entry:
  %p: ptr = alloca stack i64 @0
  %x: i64 = ptr_expose %p @0
  tail_call @sum %n, %n @0
}
")

-- Q2 A: the callee's stack bytes fit the caller's incoming area. Eight
-- `i64` parameters pass two eightbytes on the stack.
def eightArgs : String := "func @g(%a: i64, %b: i64, %c: i64, %d: i64, %e: i64, %f: i64, %g: i64, %h: i64) -> i64 {
^entry:
  ret %a @0
}
"

#guard !valid (sumAnd (eightArgs ++ "func @f() -> i64 {
^entry:
  %z: i64 = const 0 @0
  tail_call @g %z, %z, %z, %z, %z, %z, %z, %z @0
}
"))
#guard valid (sumAnd (eightArgs ++ "func @f(%a: i64, %b: i64, %c: i64, %d: i64, %e: i64, %f: i64, %g: i64, %h: i64) -> i64 {
^entry:
  tail_call @g %a, %b, %c, %d, %e, %f, %g, %h @0
}
"))

-- Q2 A: the caller's result markers agree with the callee's. A callee may
-- mark a result that the caller does not, as in the valid neighbour with
-- no marker on the caller.
def marked (callee : String) : String := sumAnd ("func @g(%a: i32) -> i8" ++ callee ++ " {
^entry:
  %b: i8 = trunc %a @0
  ret %b @0
}

func @f(%a: i32) -> i8 sext {
^entry:
  tail_call @g %a @0
}
")

#guard !valid (marked "")
#guard valid (marked " sext")
#guard valid (sumAnd "func @g(%a: i32) -> i8 sext {
^entry:
  %b: i8 = trunc %a @0
  ret %b @0
}

func @f(%a: i32) -> i8 {
^entry:
  tail_call @g %a @0
}
")

-- Q1 A follows the derivation of an allocation through `ptradd`, through
-- `fieldaddr`, and through the arguments of successor blocks. A derivation
-- used as a store address stays in the function and is valid.
#guard !valid (sumAnd "func @sink(%p: ptr) {
^entry:
  ret @0
}

func @leak(%n: i64) -> i64 {
^entry:
  %p: ptr = alloca stack i64 @0
  %k: i64 = const 1 @0
  %q: ptr = ptradd %p, %k @0
  call @sink %q @0
  tail_call @sum %n, %n @0
}
")
#guard !valid (sumAnd "func @leak(%n: i64) -> i64 {
^entry:
  %p: ptr = alloca stack i64 @0
  %k: i64 = const 1 @0
  %q: ptr = ptradd %p, %k @0
  %slot: ptr = alloca stack ptr @0
  store nonatomic %q, %slot @0
  tail_call @sum %n, %n @0
}
")
#guard valid (sumAnd "func @keep(%n: i64) -> i64 {
^entry:
  %p: ptr = alloca stack i64 2 @0
  %k: i64 = const 1 @0
  %q: ptr = ptradd %p, %k @0
  store nonatomic %n, %q @0
  tail_call @sum %n, %n @0
}
")
#guard !valid (sumAnd "aggregate @pair() memory(0) size(16) align(8) field(0, i64) field(8, i64) {
}

func @sink(%p: ptr) {
^entry:
  ret @0
}

func @leak(%n: i64) -> i64 {
^entry:
  %p: ptr = alloca stack i64 2 @0
  %f: ptr = fieldaddr @pair 1 %p @0
  call @sink %f @0
  tail_call @sum %n, %n @0
}
")
#guard valid (sumAnd "aggregate @pair() memory(0) size(16) align(8) field(0, i64) field(8, i64) {
}

func @keep(%n: i64) -> i64 {
^entry:
  %p: ptr = alloca stack i64 2 @0
  %f: ptr = fieldaddr @pair 1 %p @0
  store nonatomic %n, %f @0
  tail_call @sum %n, %n @0
}
")
#guard !valid (sumAnd "func @sink(%p: ptr) {
^entry:
  ret @0
}

func @leak(%n: i64) -> i64 {
^entry:
  %p: ptr = alloca stack i64 @0
  br ^next(%p) @0
^next(%q: ptr):
  call @sink %q @0
  tail_call @sum %n, %n @0
}
")
#guard valid (sumAnd "func @keep(%n: i64) -> i64 {
^entry:
  %p: ptr = alloca stack i64 @0
  br ^next(%p) @0
^next(%q: ptr):
  store nonatomic %n, %q @0
  tail_call @sum %n, %n @0
}
")

-- Q2 A: an `i128` takes two eightbytes, which go on the 16-byte stack
-- when fewer than two registers are free; an integer over 128 bits passes
-- in memory, its 24 bytes padded to 32; a 65-128-bit float takes an XMM
-- register or 16 stack bytes.
def sevenArgs : String := "func @g(%a: i64, %b: i64, %c: i64, %d: i64, %e: i64, %f: i64, %w: i128) -> i64 {
^entry:
  ret %a @0
}
"

#guard !valid (sumAnd (sevenArgs ++ "func @f() -> i64 {
^entry:
  %z: i64 = const 0 @0
  %w: i128 = const 0 @0
  tail_call @g %z, %z, %z, %z, %z, %z, %w @0
}
"))
#guard valid (sumAnd (sevenArgs ++ "func @f(%a: i64, %b: i64, %c: i64, %d: i64, %e: i64, %f: i64, %w: i128) -> i64 {
^entry:
  tail_call @g %a, %b, %c, %d, %e, %f, %w @0
}
"))
def wideArgs : String := "func @g(%a: i64, %b: i64, %c: i64, %d: i64, %e: i64, %w: i192) -> i64 {
^entry:
  ret %a @0
}
"

#guard !valid (sumAnd (wideArgs ++ "func @f() -> i64 {
^entry:
  %z: i64 = const 0 @0
  %w: i192 = const 0 @0
  tail_call @g %z, %z, %z, %z, %z, %w @0
}
"))
#guard valid (sumAnd (wideArgs ++ "func @f(%a: i64, %b: i64, %c: i64, %d: i64, %e: i64, %w: i192) -> i64 {
^entry:
  tail_call @g %a, %b, %c, %d, %e, %w @0
}
"))
def floatArgs : String := "func @g(%a: f32, %b: f32, %c: f32, %d: f32, %e: f32, %f: f32, %g: f32, %h: f32, %w: f128) -> f32 {
^entry:
  ret %a @0
}
"

#guard !valid (sumAnd (floatArgs ++ "func @f() -> f32 {
^entry:
  %x: f32 = const 0.0 @0
  %w: f128 = const 0.0 @0
  tail_call @g %x, %x, %x, %x, %x, %x, %x, %x, %w @0
}
"))
#guard valid (sumAnd (floatArgs ++ "func @f(%a: f32, %b: f32, %c: f32, %d: f32, %e: f32, %f: f32, %g: f32, %h: f32, %w: f128) -> f32 {
^entry:
  tail_call @g %a, %b, %c, %d, %e, %f, %g, %h, %w @0
}
"))

-- Q2 A: a result wider than two eightbytes consumes a hidden pointer
-- register before the parameters, in the caller's and in the callee's area;
-- the one spilled i64 pads the area to 16 bytes.
def sretArgs : String := "func @g(%a: i64, %b: i64, %c: i64, %d: i64, %e: i64, %f: i64) -> i128, i128 {
^entry:
  %z: i128 = const 0 @0
  ret %z, %z @0
}
"

#guard !valid (sumAnd (sretArgs ++ "func @f() -> i128, i128 {
^entry:
  %z: i64 = const 0 @0
  tail_call @g %z, %z, %z, %z, %z, %z @0
}
"))
#guard valid (sumAnd (sretArgs ++ "func @f(%a: i64, %b: i64, %c: i64, %d: i64, %e: i64, %f: i64) -> i128, i128 {
^entry:
  tail_call @g %a, %b, %c, %d, %e, %f @0
}
"))

-- Q2 A: a `zext` marker agrees with the callee's in both directions.
#guard !valid (sumAnd "func @g(%a: i32) -> i8 {
^entry:
  %b: i8 = trunc %a @0
  ret %b @0
}

func @f(%a: i32) -> i8 zext {
^entry:
  tail_call @g %a @0
}
")
#guard valid (sumAnd "func @g(%a: i32) -> i8 zext {
^entry:
  %b: i8 = trunc %a @0
  ret %b @0
}

func @f(%a: i32) -> i8 zext {
^entry:
  tail_call @g %a @0
}
")
#guard valid (sumAnd "func @g(%a: i32) -> i8 zext {
^entry:
  %b: i8 = trunc %a @0
  ret %b @0
}

func @f(%a: i32) -> i8 {
^entry:
  tail_call @g %a @0
}
")

-- Q1 A counts the operands of another dialect's op too. The view below
-- pretends that `%p`'s only user is a foreign op, and the rule rejects the
-- function for it.
def hideAdd : DialectView CoreDialect CoreDialect :=
  ⟨fun o => match o with | .add _ _ => none | o => some o, some⟩

def quirkFunc : Func CoreDialect :=
  ⟨"q", [("n", .int 64)], [.int 64],
    ⟨none, [⟨"e", [],
      [⟨[("p", .ptr 0)], .alloca .stack (.int 64) 1 none 0, [], [], [], 0⟩,
       ⟨[], .add 64 {}, ["p"], [], [], 0⟩,
       ⟨[], .tailCall "sum" [.int 64], ["p"], [], [], 0⟩]⟩]⟩, [], [], false, .internal⟩

#guard !decide (Core.Func.TailValid hideAdd
  ⟨fun _ => none, fun _ => none, quirkFunc.allBlocks, fun _ => none, fun _ => none, fun _ => .default⟩
  quirkFunc)


end KoanTest.TailCalls
