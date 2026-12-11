import KoanRef.MachineBound
import KoanTest.TailDialect

/-!
The cut of the space bound is necessary (#222). `@countf`'s chain returns
into a caller that makes an ordinary call, and that caller's callee makes
another: after the return, the machine's stack has two calls waiting where
the chain started with one. `Pause.PopIn` names the return, so `ChainReaches`
stops there; a relation without that premise would have to assume the stack
that these states falsify.
-/

namespace KoanTest.Tail

open Koan Memory KoanRef KoanRef.Machine

/- `@push2` calls the chain `@countf` by an ordinary call as its first step. -/
def push2 : Func TailDialect :=
  fn "push2" [int 8] [mk [("r", int 8)] (.call 8 "countf") ["x"], mk [] (.ret 8) ["r"]]

/- `@afterRet` calls the chain `@countf`, then makes an ordinary call to
`@push2`, so after the chain returns a caller is pushed and then another. -/
def afterRet : Func TailDialect :=
  fn "afterRet" [int 8] [mk [("r", int 8)] (.call 8 "countf") ["x"],
    mk [("d", int 8)] (.call 8 "push2") ["x"], mk [] (.ret 8) ["r"]]

/- The module of the cut: the chain `@countf` and the two callers above it. -/
def cutModule : Module TailDialect :=
  { items := [.func push2, .func afterRet, .func countf], locs := [(0, .unknown)] }

/- The value the cut's caller passes on, which takes the chain's recursive
branch to its choice. -/
def cutVal : DVal TailDialect := ⟨int 8, (.value 1 : toType (int 8))⟩

/- The frame of `@afterRet`'s call: after the chain returns, its `os` makes
the ordinary call to `@push2`. -/
def cutCaller : Operation TailDialect := mk [("r", int 8)] (.call 8 "countf") ["x"]

def cutFrame : Frame TailDialect :=
  ⟨100, afterRet, Bindings.ofEnv [("x", cutVal)], cutCaller,
    [mk [("d", int 8)] (.call 8 "push2") ["x"], mk [] (.ret 8) ["r"]], "countf"⟩

/- What waits for the chain: `@afterRet`'s call, with the slot of its one
result, which the dialect's default hooks leave empty. -/
def cutWait : Wait TailDialect := ⟨some cutFrame, countf.resultAttrsAll, [none]⟩

/- The chain state at its return, with the cut's caller waiting. -/
def cutState : Cur TailDialect Empty (Memories Unit (fun _ => 0)) :=
  .ret [cutVal] 100 (Memories.empty.enter)

/- The return is a pop of the base frame: `Pause.PopIn` holds at the chain
state with the cut's caller waiting. -/
theorem cut_pops : Pause.PopIn (ε := Empty) (N := Unit) (u := fun _ => 0)
    (fun _ => false) cutModule cutState [cutWait] :=
  Pause.PopIn.ret

/- The chain state is a state the bound may start from. -/
theorem cut_chain : cutState.ChainState (N := Unit) (u := fun _ => 0) (ε := Empty)
    cutModule countfChain := trivial

/- The actual step from the returning chain state stops at a choice of the
chain's recursive branch, after the return and the two ordinary calls: two
callers wait where one waited before. -/
#guard (match Machine.advance cutModule (fun vs _ => vs) cutState [cutWait] with
  | .choose _ _ k => (k 0).2.length == 2
  | .leaf _ => false)

/- The step is a machine step, so `Reaches` reaches the state after the
return, whose stack differs from the chain's start. -/
theorem cut_reaches {w : Nat} {kd : ChoiceKind}
    {k : BitVec w → Cur TailDialect Empty (Memories Unit (fun _ => 0)) ×
      List (Wait TailDialect)}
    (hadv : Machine.advance cutModule (fun vs _ => vs) cutState [cutWait] =
      .choose w kd k) :
    Machine.Reaches (ε := Empty) cutModule (fun vs _ => vs)
      (cutState, [cutWait]) (k 0) :=
  Machine.Reaches.choose 0 (Machine.Reaches.refl _) hadv

end KoanTest.Tail
