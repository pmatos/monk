import KoanRef.RunArgs

/-! Enter the production CLI's parsed function with and without a world.
The scripted access checks the real operand first and keeps every prior
event on UB. A malformed script produces an argument diagnostic. -/

namespace KoanTest.ScriptedVolatile

open Koan KoanRef

private def program := include_str "../../tests/koan/canonical/volatile-observed.koan"

private def run (source name : String) (args : List String) (world : Option (List WorldAnswer)) :=
  runBytes "volatile.koan" source.toUTF8 defaultFuel name args (.scripted []) .single world

private def empty : WorldAnswer := ⟨[], []⟩
private def seven : WorldAnswer := ⟨["7"], []⟩

#guard (run program "@test" ["3"] none).out ==
  "{\"kind\":\"ub\",\"reason\":\"a volatile access has no meaning without a world\",\"choices\":0}"
#guard (run program "@test" ["3"] (some [empty, seven])).out ==
  "{\"kind\":\"return\",\"values\":[\"7\",\"3\"],\"trace\":[{\"event\":{\"kind\":\"volatile-store\",\"memory\":0,\"location\":\"poison\",\"value\":{\"type\":\"i8\",\"value\":\"3\"}},\"answer\":{\"values\":[],\"actions\":[]}},{\"event\":{\"kind\":\"volatile-load\",\"memory\":0,\"location\":\"poison\",\"type\":\"i8\"},\"answer\":{\"values\":[{\"type\":\"i8\",\"value\":\"7\"}],\"actions\":[]}}],\"escaped\":[],\"memory\":[],\"choices\":0}"
#guard (run program "@test" ["3"] (some [empty])).err.contains "there is no answer for the volatile access"
#guard (run program "@test" ["3"] (some [empty, seven, empty])).err.contains "the script answers 3"
#guard (run program "@test" ["3"] (some [⟨[], [.alloc 0 1 0]⟩, seven])).err.contains "rejects this reply"

private def loadFirst := "func @read(%p: ptr) -> i8 {
^entry:
  %v: i8 = load nonatomic volatile %p @0
  ret %v @0
}
locs {
  @0 = unknown
}
"

#guard (run loadFirst "@read" ["poison"] none).out.contains volatileAccessUB
#guard (run loadFirst "@read" ["poison"] (some [])).out ==
  "{\"kind\":\"ub\",\"reason\":\"a load through a poison pointer\",\"trace\":[],\"choices\":0}"

private def storeThenFault := "func @check(%invalid: ptr, %x: i8) -> i8 {
^entry:
  %p: ptr = alloca stack i8 @0
  store nonatomic volatile %x, %p @0
  %bad: i8 = load nonatomic volatile %invalid @0
  ret %bad @0
}
locs {
  @0 = unknown
}
"

/- The failing load consumes no answer. The program fault keeps the
already completed private store, even though its access location is hidden. -/
#guard (run storeThenFault "@check" ["poison", "3"] (some [empty])).out ==
  "{\"kind\":\"ub\",\"reason\":\"a load through a poison pointer\",\"trace\":[{\"event\":{\"kind\":\"volatile-store\",\"memory\":0,\"location\":\"poison\",\"value\":{\"type\":\"i8\",\"value\":\"3\"}},\"answer\":{\"values\":[],\"actions\":[]}}],\"choices\":0}"

end KoanTest.ScriptedVolatile
