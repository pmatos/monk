import Koan.Execution.ExternalCallPlaces
import Koan.Execution.CallbackRequests
import Koan.Execution.TraceStepWays

/-!
# Following a direct or selected dispatch

A call selects a symbol in its current table, retaining any acts emitted while selecting a function pointer. A definition enters its own frame. A declaration gives the world the same framed function entry for each callback.
-/

namespace Koan.CallInteraction

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  {m : Type → Type} [Monad m] [LawfulMonad m] [MonadFrame m] [DialectDenote d m]
  (respond : Respond d m) (M : Module d)

/-- The actual evaluator at an intermediate program point. -/
abbrev program (n : Nat) (f : Func d) (env : Env d) (os : List (Operation d)) : BodyResult d m :=
  Func.runOps (protocol := .ofResponses respond) M n f env os

/-- A dispatched program function enters its own frame. The same continuation
also executes every function entered from a declared external call. -/
def enter (n : Nat) (g : Func d) (args : List (DVal d)) : BodyResult d m :=
  Func.callWith (fun g env os => Func.runOps (protocol := .ofResponses respond) M n g env os) g args

/-- Both direct and picked calls dispatch through the current module table.
The callback-producing declaration gets the same program entry as an internal call. -/
def dispatch (n : Nat) (name : Name) (types : List d.Ty) (args : List (DVal d))
    (results : List d.Ty) (site : List (List Attr)) : BodyResult d m :=
  match M.func? name with
  | some g => enter respond M n g args
  | none => if M.declares name types results then
      CallInteraction.interactCall
        (fun mod name params args results fuel enter =>
          exchange (respond mod name params results) fuel enter fuel (Nat.le_refl _) (.invoke args))
        M name types args results site n (fun k _ => enter respond M k)
    else liftExcept (stuck s!"@{name} is not a function or a declaration of the call's types")

def resume (n : Nat) (f : Func d) (env : Env d) (o : Operation d) (os : List (Operation d))
    (name : Name) (out : Result (List (DVal d) × Nat)) : BodyResult d m := do
  match out with
  | .fuelExhausted => pure .fuelExhausted
  | .ret (vs,k) =>
    if vs.map (·.1) = returnTypes o.op then
      let env' ← liftExcept (env.bind (o.results.map (·.1)) vs "an op names a number of results other than it gives")
      program respond M (min k n) f env' os
    else
      if (M.func? name).isSome then liftExcept (stuck s!"@{name} returns values of types other than its call's result types")
      else liftExcept (stuck s!"@{name} gives values of types other than its call's result types")

theorem fixed {n : Nat} {f : Func d} {env : Env d} {o : Operation d} {os : List (Operation d)}
    {args : HVector toType (sig o.op)} {name : Name} (region : o.ownsCoreRegion = false)
    (operands : env.operands (sig o.op) o.operands = .ok args) (nonterm : isTerminator o.op = false)
    (callee : callee? o.op = some (.fixed name)) :
    program respond M (n+1) f env (o::os) =
      (dispatch respond M n name (sig o.op) args.toDVals (returnTypes o.op) (siteAttrs o.op) >>= resume respond M n f env o os name) := by
  have ok : (liftExcept (Except.ok (ε := Stuck) args) : ExceptT Stuck m _) = pure args := rfl
  simp only [program,Func.runOps,region,Bool.false_eq_true,ite_false,operands,ok,pure_bind,nonterm,callee]
  cases hg : M.func? name with
  | some g =>
    simp only [dispatch,hg,enter]
    congr 1
    funext out
    rcases out with ⟨vs,k⟩ | _
    · simp [resume,hg,program]
    · rfl
  | none =>
    simp only [dispatch,hg]
    split
    · dsimp only [ofResponses]
      congr 1
      funext out
      rcases out with ⟨vs,k⟩ | _
      · simp [resume,hg,program]
      · rfl
    · simp [liftExcept,stuck]

/-- A picked call runs the dialect's selection on the live operands and table
before entering the same dispatch point used by a fixed call. -/
theorem picked {n : Nat} {f : Func d} {env : Env d} {o : Operation d} {os : List (Operation d)}
    {args : HVector toType (sig o.op)} (region : o.ownsCoreRegion = false)
    (operands : env.operands (sig o.op) o.operands = .ok args) (nonterm : isTerminator o.op = false)
    (callee : callee? o.op = some .picked) :
    program respond M (n+2) f env (o::os) = (do
      let name ← ExceptT.lift (DialectDenote.pick o.op (M.callable (sig o.op).tail (returnTypes o.op)) args)
      let out ← dispatch respond M n name (sig o.op).tail args.tail.toDVals (returnTypes o.op)
        (siteAttrs o.op)
      resume respond M n f env o os name out) := by
  have ok : (liftExcept (Except.ok (ε := Stuck) args) : ExceptT Stuck m _) = pure args := rfl
  simp only [program,Func.runOps,region,Bool.false_eq_true,ite_false,operands,ok,pure_bind,nonterm,callee]
  congr 1
  funext name
  cases hg : M.func? name with
  | some g =>
    simp only [dispatch,hg,enter]
    congr 1
    funext out
    rcases out with ⟨vs,k⟩ | _
    · simp [resume,hg,program]
    · rfl
  | none =>
    simp only [dispatch,hg]
    split
    · dsimp only [ofResponses]
      congr 1
      funext out
      rcases out with ⟨vs,k⟩ | _
      · simp [resume,hg,program]
      · rfl
    · simp [liftExcept,stuck]

end Koan.CallInteraction

namespace Koan.CallInteraction

open Memory

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  {A N : Type} [DecidableEq N] {w : N → Nat}
  [DialectDenote d (TraceM (Step A) (TraceState N w))]
  (respond : Respond d (TraceM (Step A) (TraceState N w))) (M : Module d)

theorem dispatch_up (j n : Nat) (name : Name) (ts : List d.Ty) (vs : List (DVal d)) (rs : List d.Ty)
    (site : List (List Attr)) :
    Up j (dispatch respond M n name ts vs rs site) (dispatch respond M (n+j) name ts vs rs site) := by
  have body : ∀ i g args, Up j (enter respond M i g args) (enter respond M (i+j) g args) := by
    intro i g args
    exact Up.callWith fun g env ops => runOps_up j respond M i g env ops
  unfold dispatch
  split
  · apply body
  · split
    · exact interactCall_up fun _ _ _ =>
        exchange_up j _ _ n (fun i _ g args => body i g args) n (Nat.le_refl _) _
    · apply Up.stuck

theorem resume_ret (n k : Nat) (f : Func d) (env next : Env d) (o : Operation d) (os : List (Operation d))
    (name : Name) (values : List (DVal d)) (types : values.map (·.1) = returnTypes o.op)
    (bound : env.bind (o.results.map (·.1)) values "an op names a number of results other than it gives" = .ok next) :
    resume respond M n f env o os name (.ret (values,k)) = program respond M (min k n) f next os := by
  simp only [resume,types,ite_true,bound]
  have ok : (liftExcept (Except.ok (ε := Stuck) next) : ExceptT Stuck (TraceM (Step A) (TraceState N w)) _) = pure next := rfl
  rw [ok,pure_bind]

end Koan.CallInteraction

namespace Koan.CallInteraction

open Memory

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  {A N : Type} [DecidableEq N] {w : N → Nat} [DialectDenote d (TraceM (Step A) (TraceState N w))]
  (respond : Respond d (TraceM (Step A) (TraceState N w))) {M : Module d}

/-- Install the trace and live state of a real direct or indirect dispatch
in the caller. A picked function's selection may itself have emitted acts. -/
theorem selectedPath {n k : Nat} {f : Func d} {env : Env d} {o : Operation d} {os : List (Operation d)}
    {args : HVector toType (sig o.op)} {sym : Name} {ts : List d.Ty} {vals : HVector toType ts}
    {s after : TraceState N w} {t : List (Step A)} {out : CompletedEnd d (Step A) (TraceState N w)}
    (region : o.ownsCoreRegion = false) (operands : env.operands (sig o.op) o.operands = .ok args)
    (nonterm : isTerminator o.op = false) (call : Func.TCallsAt M o args s n sym ts vals k t after)
    (path : (dispatch respond M k sym ts vals.toDVals (returnTypes o.op) (siteAttrs o.op) >>= resume respond M k f env o os sym).run after out) :
    (program respond M (n+1) f env (o::os)).run s (out.after t) := by
  cases call with
  | fixed callee =>
    rw [fixed respond M region operands nonterm callee,TraceEnd.after_nil]
    exact path
  | picked callee select =>
    rw [picked respond M region operands nonterm callee]
    exact (TraceM.run_lift_bind _ _ _ _).2 (.inl ⟨_,_,_,out,select,path,rfl⟩)

end Koan.CallInteraction
