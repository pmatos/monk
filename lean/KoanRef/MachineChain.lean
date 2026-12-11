import KoanRef.MachineSpace

/-!
# The space of a chain of tail calls

`KoanRef.MachineSpace` proves, per state, which functions wait: a call pushes
what waits for it and nothing else, and a tail call runs its callee with
the functions that wait as they were. This module bounds the waiting callers
across a whole run under one call that is not a tail call, the common case.

The bound starts from a state that runs a chain of tail calls: the function
it runs makes no call that is not a tail call
(`KoanRef.Machine.Func.TailCallsOnly`), and so does each function the chain
can reach, by a named tail call or by one that picks its callee, with
`KoanRef.Machine.Module.TailChain`. A chain that picks its callee keeps the
space promise only when the rule that picks returns only functions that the
chain holds of; the machine's tail call is a function of the module whose
results are the caller's, so the bound states this of the pick rule as the
`Module.TailChain.picks` obligation of the dialect.

The pause of a chain state either keeps its chain and its stack, or returns
(`KoanRef.MachinePause` names the return); a whole run before the return is
in `KoanRef.MachineBound`.
-/

namespace KoanRef.Machine

open Koan Memory

variable {d : Dialect} [TyDenote d.Ty] [DialectSignature d] {ε : Type}

/-- Every result of a tree satisfies `good`. -/
def ChoiceTree.All {ε α : Type} (good : α → Prop) : ChoiceTree ε α → Prop
  | .pure a => good a
  | .ub _ => True
  | .noOutcome _ => True
  | .choose _ _ k => ∀ b, All good (k b)

/-- Every name that a tree can pick names a function that `P` holds of. -/
def ChoiceTree.Picks (M : Module d) (P : Func d → Prop) {α : Type} :
    ChoiceTree ε (Name × α) → Prop :=
  ChoiceTree.All fun p => ∀ g, M.func? p.1 = some g → P g

variable {N : Type} [DecidableEq N] {u : N → Nat} [DecidableEq d.Ty] [DialectCall d]
  [DialectDenote d (StateT (Memories N u) (ChoiceTree ε))]

/-- A set `P` of the functions of the module, closed under the chain of tail
calls the machine runs: a function it holds of makes no call that is not a
tail call, every function that a tail call of it names is one it holds of,
and every function that a picked tail call of it can return, along any path
of the rule's choice tree, is one it holds of. -/
structure Module.TailChain (M : Module d) (P : Func d → Prop) : Prop where
  noCall : ∀ f, P f → Func.TailCallsOnly f
  fixed : ∀ f, P f → ∀ b ∈ f.blocks, ∀ o ∈ b.body, ∀ s g,
    isTerminator o.op = true → callee? o.op = some (.fixed s) → M.func? s = some g → P g

/-- The ops that a chain function runs keep the chain: `P` holds of the
function, no op that is not a terminator calls a function, every function a
tail call names is one `P` holds of, and every function a picked tail call
can return is one `P` holds of. -/
def Cur.TailChainOps (M : Module d) (P : Func d → Prop) (f : Func d)
    (os : List (Operation d)) : Prop :=
  P f
  ∧ (∀ o ∈ os, isTerminator o.op = false → callee? o.op = none)
  ∧ (∀ o ∈ os, ∀ s g, isTerminator o.op = true → callee? o.op = some (.fixed s) →
      M.func? s = some g → P g)
  ∧ (∀ o ∈ os, ∀ (args : HVector toType (sig o.op)) (S : Memories N u),
      callee? o.op = some .picked →
        ChoiceTree.Picks M P
          ((DialectDenote.pick (m := StateT (Memories N u) (ChoiceTree ε)) o.op
            (M.tailCallable (sig o.op).tail f.results f.resultAttrsAll) args).run S))

/-- A state of the machine runs a chain of tail calls: it runs a function
that `P` holds of, from ops of which none is a call that is not a tail call
and each of whose tail calls reaches a function that `P` holds of; it is not
about to make a call that is not a tail call, nor in one, nor giving a
call's results. A tail call's callee, as it receives its arguments, runs
the ops of its entry block next. -/
def Cur.TailOnlyIn (M : Module d) (P : Func d → Prop)
    (ok : Func d → List (Operation d) → Prop) : Cur d ε σ → Prop
  | .ops _ f _ os _ | .den _ f _ _ os _ | .arg _ f os _ => ok f os
  | .ex _ f _ _ _ _ => P f
  | .pk .. | .call .. | .slot .. | .leave .. => False
  | .ret .. => True
  | .tail _ f s _ _ => P f ∧ ∀ g, M.func? s = some g → P g
  | .tpk _ f _ t => P f ∧ ChoiceTree.Picks M P t

/-- A state of the machine runs a chain of tail calls that `P` holds of. -/
abbrev Cur.ChainState (M : Module d) (P : Func d → Prop) : Cur d ε (Memories N u) → Prop :=
  Cur.TailOnlyIn M P (Cur.TailChainOps (N := N) (u := u) (ε := ε) M P)

end KoanRef.Machine
