import Koan.Execution.ReachOp
import KoanRef.Validate

/-!
`koan-ref run --world` asks `SymbolTable.reachesOp` which machine runs an
entry (`KoanRef.runWorldInput`). The spec compiles `Func.allOps`, and every
function from `SymbolTable.callees` to `SymbolTable.reachesOp` built on it,
before `KoanRef.allBlocks_eq_allBlocks` exists, so their compiled code walks
a function's blocks with the spec's mutual recursion, one stack frame per
op of a block. The copies here are compiled after that theorem, each after
the one it calls, and proved equal to the spec's: by `rfl`, and for the
well-founded `SymbolTable.reach` by its functional induction. `@[csimp]`
makes `koan-ref` call the copies, which take no stack per op or per block.
-/

namespace KoanRef

open Koan

variable {d : Dialect}

/-- `Func.allOps`, compiled after `allBlocks_eq_allBlocks`. -/
def allOps (f : Func d) : List (Operation d) := f.allBlocks.flatMap (·.body)

@[csimp] theorem allOps_eq_allOps : @Func.allOps = @allOps := rfl

variable [DialectSignature d] [DialectCall d]

/-- `SymbolTable.callees`, compiled after `allOps_eq_allOps`. -/
def callees (t : SymbolTable d) (f : Func d) : List Name :=
  (f.allOps.filterMap Operation.call?).filter fun s => (t.func? s).isSome

@[csimp] theorem callees_eq_callees : @SymbolTable.callees = @callees := rfl

/-- `SymbolTable.reach`, compiled after `callees_eq_callees`. -/
def reach (t : SymbolTable d) (work seen : List Name) : List Name :=
  match work with
  | [] => seen
  | s :: work =>
    if _hs : s ∈ seen then reach t work seen
    else match _hf : t.func? s with
      | some f => reach t (t.callees f ++ work) (seen ++ [s])
      | none => reach t work seen
termination_by (t.unseen seen, work.length)
decreasing_by
  · exact Prod.Lex.right _ (Nat.lt_succ_self _)
  · exact Prod.Lex.left _ _ (SymbolTable.unseen_lt _hs _hf)
  · exact Prod.Lex.right _ (Nat.lt_succ_self _)

theorem reach_eq (t : SymbolTable d) (work seen : List Name) : t.reach work seen = reach t work seen := by
  fun_induction reach t work seen <;> rw [SymbolTable.reach] <;> (try simp_all) <;> split <;> simp_all

@[csimp] theorem reach_eq_reach : @SymbolTable.reach = @reach := by
  funext d _ _ t work seen
  exact reach_eq t work seen

/-- `Func.hasOp`, compiled after `allOps_eq_allOps`. -/
def hasOp (test : d.Op → Bool) (f : Func d) : Bool := f.allOps.any (fun o => test o.op)

@[csimp] theorem hasOp_eq_hasOp : @Func.hasOp = @hasOp := rfl

/-- `Func.picks`, compiled after `allOps_eq_allOps`. -/
def picks (f : Func d) : Bool := f.allOps.any Operation.picks

@[csimp] theorem picks_eq_picks : @Func.picks = @picks := rfl

/-- `SymbolTable.reachesPick`, compiled after the copies it calls. -/
def reachesPick (t : SymbolTable d) (f : Func d) : Bool :=
  f.picks || (t.reach (t.callees f) []).any fun n => (t.func? n).any Func.picks

@[csimp] theorem reachesPick_eq_reachesPick : @SymbolTable.reachesPick = @reachesPick := rfl

/-- `SymbolTable.reachesOp`, compiled after the copies it calls. -/
def reachesOp (test : d.Op → Bool) (t : SymbolTable d) (f : Func d) : Bool :=
  f.hasOp test || (t.reach (t.callees f) []).any (fun n => (t.func? n).any (Func.hasOp test)) ||
    (t.reachesPick f && t.funcs.any (Func.hasOp test))

@[csimp] theorem reachesOp_eq_reachesOp : @SymbolTable.reachesOp = @reachesOp := rfl

end KoanRef
