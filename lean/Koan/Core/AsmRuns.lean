import Koan.Core.AsmPrimitive
import Koan.Core.Event
import Koan.Core.Semantics
import Koan.Core.Poison
import Koan.Core.Validation
import Koan.Execution.MemoryRuns
import Koan.Execution.RunStart
import Koan.Execution.SummaryLaws
import Koan.Execution.ReachOp

/-!
# Installing assembly for a complete run

Functions, recursion, branches, frames and ordinary operations continue through
the general interpreter. A run gets one fixed oracle for all unobservable
assembly across every call. In a run without a world the oracle and ordered
answers range over the legal choices; external calls retain their world-free
stand-in. The memory state carries the escaped allocations between operations. An
entry reaches assembly (`reachesAssembly`) when it, or a function its calls
may reach, contains an `asm` instruction. Once the reached functions contain
an indirect call, every function of the table counts as reachable.
-/

namespace Koan.Core

open Memory

variable {N : Type} [DecidableEq N] (lay : N → MemLayout) (μ : Nat → N) (items : RunItems)

abbrev AsmMachine (N : Type) (w : N → Nat) :=
  TraceM (Act Event AsmTraceAnswer) (TraceState N w)

/-- Lift the dynamically typed answer into the statically typed result vector.
Each accepted answer has already been checked against the declared types. -/
def denoteAsm (oracle : AsmOracle N) (b : AsmBlock) (ts rs : List Ty)
    (args : HVector toType ts) : AsmMachine N (unitsOf lay) (HVector toType rs) :=
  TraceM.mapActs (fun a => [⟨.asm a.event, a.answer⟩]) (typedAsm μ oracle b ts rs args)

variable [DialectMemDenote CoreDialect]

/-- The op-level installation shared by execution with a world and without
one. The supplied external call handler distinguishes these two interpreters. -/
@[instance_reducible] def asmRunAt (oracle : AsmOracle N)
    (external : Name → List (DVal CoreDialect) → List Ty → AsmMachine N (unitsOf lay) (List (DVal CoreDialect))) :
    DialectRun CoreDialect (AsmMachine N (unitsOf lay)) :=
  letI := DialectMemDenote.denoteAt (d := CoreDialect) lay μ items
  { denote op args := match op, args with
      | .asmBlock b ts rs, args => denoteAsm lay μ oracle b ts rs args
      | op, args => TraceM.liftMem (DialectDenote.denote (d := CoreDialect) op args)
    exit op args := TraceM.liftMem (DialectDenote.exit (d := CoreDialect) op args)
    pick op ok args := TraceM.liftMem (DialectDenote.pick (d := CoreDialect) op ok args)
    resultSlot as t := TraceM.liftMem (DialectDenote.resultSlot (d := CoreDialect) as t)
    enterArg as t x := TraceM.liftMem (DialectDenote.enterArg (d := CoreDialect) as t x)
    leaveResult as t slot x :=
      TraceM.liftMem (DialectDenote.leaveResult (d := CoreDialect) as t slot x)
    extCall := external }

/-- Genuine external calls share the trace with observable assembly. Their
ordinary return value and memory actions retain their existing form. -/
@[instance_reducible] def asmWithWorld (oracle : AsmOracle N) : DialectRun CoreDialect (AsmMachine N (unitsOf lay)) :=
  asmRunAt lay μ items oracle fun g args rs =>
    TraceM.mapActs (fun a => [⟨a.event, .returned a.answer⟩]) (traceExtCall μ g args rs)

/-- Run the real module with no supplied assembly answers. The choice of oracle
surrounds the whole run, including nested calls. The returned state retains the
memory and escape observations. -/
def asmMemoryRuns (mod : Module CoreDialect) (f : Func CoreDialect)
    (args : HVector toType (f.params.map (·.2))) (fuel : Nat) :
    SetM (Except Stuck (Result (List (DVal CoreDialect))) × TraceState N (unitsOf lay)) :=
  let program (oracle : AsmOracle N) :=
    letI := asmRunAt lay μ items oracle fun _ _ _ => MonadUB.ub extCallUB
    (f.run mod (m := AsmMachine N (unitsOf lay)) args fuel).run
  asmNoWorld program (TraceState.init (RunItems.start CoreDialect lay μ items))

/-- The op sites whose memory refinement needs an access agreement. -/
def Op.isAssembly : Op → Bool
  | .asmBlock .. => true
  | _ => false

/-- Any operation of the function can be an assembly site. -/
def hasAssembly (f : Func CoreDialect) : Bool := f.hasOp Op.isAssembly

/-- Use the same recursive call graph as the effect summaries. The entry
may be supplied directly rather than looked up by name. A sibling that
cannot be called contributes none of its assembly to this entry, but an
indirect call in reach may select any function of the table. -/
def reachesAssembly (t : SymbolTable CoreDialect) (f : Func CoreDialect) : Bool :=
  t.reachesOp Op.isAssembly f

omit [DialectMemDenote CoreDialect] in
theorem reachesAssembly_eq_false (t : SymbolTable CoreDialect) (f : Func CoreDialect) :
    reachesAssembly t f = false ↔ hasAssembly f = false ∧
      (∀ name ∈ t.reach (t.callees f) [], ∀ g, t.func? name = some g → hasAssembly g = false) ∧
      (t.reachesPick f = true → ∀ g ∈ t.funcs, hasAssembly g = false) := by
  unfold reachesAssembly hasAssembly
  exact SymbolTable.reachesOp_eq_false Op.isAssembly t f

/-- A core module uses its own data layout, memory numbering and initial
allocations. The state-free result projection observes its returned values. -/
def asmModuleRuns (mod : Module CoreDialect) (f : Func CoreDialect)
    (args : HVector toType (f.params.map (·.2))) (fuel : Nat) :
    SetM (Except Stuck (Result (List (DVal CoreDialect)))) :=
  Prod.fst <$> asmMemoryRuns mod.layout.entry id mod.runItems mod f args fuel

end Koan.Core
