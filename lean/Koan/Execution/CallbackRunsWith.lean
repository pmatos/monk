import Koan.Execution.CallbackRuns

/-!
# Callback runs over a chosen traced semantics

The whole-program runs with callbacks (`Koan.Execution.CallbackRuns`) take
each op's traced rule from the dialect's `DialectTrace` instance, with its
events and answers. Here the same runs take any traced rule for the ops,
with any events `E` and answers `A`: a run that answers inline assembly
from a keyed table, and records an assembly fault as an answer, is one.
Ordinary acts stay ordinary phases, each instruction and each initial
external call is marked, and erasing the marks gives the unmarked run,
including every nested callback. At the dialect's own traced rule these
runs are the callback runs of `Koan.Execution.CallbackRuns`.
-/

namespace Koan.CallbackRunsWith

open Memory CallbackWorld

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d]
  [DialectCall d] [DialectValidation d]
  [TyRefinement d.Ty] [TyPointers d.Ty] {E A N : Type} [DecidableEq N]
  (lay : N → MemLayout) (names : Nat → N)
  (ops : DialectDenote d (TraceM (Act E A) (TraceState N (unitsOf lay))))

/-- An act of the chosen traced rule, as an ordinary phase of a callback trace. -/
def inject (a : Act E A) : List (Phases d E A) := [⟨.inl a.event, .inl a.answer⟩]

/-- The chosen traced rule of each op, each act an ordinary phase. -/
@[instance_reducible] def tracedOps : DialectDenote d (TraceM (Phases d E A) (TraceState N (unitsOf lay))) :=
  { denote := fun o args => TraceM.mapActs inject (ops.denote o args)
    exit := fun o args => TraceM.mapActs inject (ops.exit o args)
    pick := fun o good args => TraceM.mapActs inject (ops.pick o good args)
    resultSlot := fun as t => TraceM.mapActs inject (ops.resultSlot as t)
    enterArg := fun as t x => TraceM.mapActs inject (ops.enterArg as t x)
    leaveResult := fun as t slot x => TraceM.mapActs inject (ops.leaveResult as t slot x) }

/-- Each op shows a step before it runs by its chosen traced rule. -/
@[instance_reducible] def markedOps : DialectDenote d (TraceM (Step (Phases d E A)) (TraceState N (unitsOf lay))) :=
  let traced := tracedOps lay ops
  { denote := fun o args => mark true (traced.denote o args)
    exit := fun o args => mark true (traced.exit o args)
    pick := fun o good args => mark true (traced.pick o good args)
    resultSlot := fun as t => mark false (traced.resultSlot as t)
    enterArg := fun as t x => mark false (traced.enterArg as t x)
    leaveResult := fun as t slot x => mark false (traced.leaveResult as t slot x) }

variable (surface : Surface d E A) (access : Permissions d)

/-- A world response, marked when it starts an external call and unmarked
when it resumes the same call after a callback. -/
def markedResponse : Respond d (TraceM (Step (Phases d E A)) (TraceState N (unitsOf lay))) :=
  fun M name params results phase => mark (match phase with | .invoke _ => true | .returned _ => false)
    (respond surface access names M name params results phase)

/-- Erasing the marks of a whole function run gives its unmarked run,
inside every callback body and its nested declarations too. -/
theorem erase (mod : Module d) (f : Func d) (args : HVector toType (f.params.map (·.2))) (fuel : Nat) :
    letI := tracedOps lay ops
    letI := markedOps lay ops
    ((MonadMorphism.mapActs (TraceState N (unitsOf lay)) Step.acts).except Stuck).map
      (f.run (interaction := .ofResponses (markedResponse lay names surface access)) mod args fuel) =
      f.run (interaction := .ofResponses (respond surface access names)) mod args fuel := by
  letI := tracedOps lay ops
  letI := markedOps lay ops
  let φ := MonadMorphism.mapActs (TraceState N (unitsOf lay)) (@Step.acts (Phases d E A))
  have hm : φ.MapsDenote (d := d) :=
    ⟨fun _ _ => erase_mark true _, fun _ _ => erase_mark true _, fun _ _ _ => erase_mark true _,
      fun _ _ => erase_mark false _, fun _ _ _ => erase_mark false _,
      fun _ _ _ _ => erase_mark false _⟩
  apply CallInteraction.run_map φ hm (MonadMorphism.mapActs_mapsFrame _) _ _ _ mod f args fuel
  intro M g ts rs phase
  exact erase_mark _ _

/-- The marked runs of a function from a given traced state, with the
every-world callback protocol, at a budget. -/
def runsFrom (mod : Module d) (f : Func d) (args : HVector toType (f.params.map (·.2)))
    (initial : TraceState N (unitsOf lay)) (fuel : Nat) :=
  letI := markedOps lay ops
  (f.run (interaction := .ofResponses (markedResponse lay names surface access)) mod args fuel).run initial

variable [DialectEffects d] in
/-- The observed runs of a function: its marked runs from the module's start
allocations, each return seen at its end through the memories named by `μ`,
with the escaped allocations and the module's global roots, comparing no
addresses. -/
def observedRuns (ρ : DialectEffects.Mem d → N) (items : RunItems) (μ : Nat → N) (mod : Module d) (f : Func d) :
    FuncTraceRuns (HVector toType (f.params.map (·.2))) (Phases d E A) (ObservedEnd (unitsOf lay) μ (List (DVal d))) :=
  fun args fuel e => ∃ out,
    runsFrom lay names ops surface access mod f args (TraceState.init (RunItems.start d lay ρ items)) fuel out ∧
      e = out.map fun p => (p.2.2.endOf μ .ignore (items.globalRoots d ρ) p.1,p.2.1)

end Koan.CallbackRunsWith

namespace Koan.CallbackWorld

open Memory

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d]
  [DialectCall d] [DialectEffects d] [DialectTrace d] [DialectValidation d]
  [TyRefinement d.Ty] [TyPointers d.Ty] {N : Type} [DecidableEq N]
  (lay : N → MemLayout) (names : Nat → N) (ρ : DialectEffects.Mem d → N) (items : RunItems)
  (surface : Surface d (DialectTrace.Event d) (DialectTrace.Answer d)) (access : Permissions d)

omit [DecidableEq d.Ty] [DialectCall d] [DialectValidation d] [TyRefinement d.Ty] [TyPointers d.Ty] in
/-- The callback runs' traced ops are the chosen-rule traced ops at the
dialect's traced rule. -/
theorem tracedOps_eq_with :
    tracedOps (d := d) lay ρ items =
      CallbackRunsWith.tracedOps lay (DialectTrace.traceAt (d := d) lay ρ items).toDialectDenote :=
  rfl

omit [DecidableEq d.Ty] [DialectCall d] [DialectValidation d] [TyRefinement d.Ty] [TyPointers d.Ty] in
/-- The callback runs' marked ops are the chosen-rule marked ops at the
dialect's traced rule. -/
theorem markedOps_eq_with :
    markedOps (d := d) lay ρ items =
      CallbackRunsWith.markedOps lay (DialectTrace.traceAt (d := d) lay ρ items).toDialectDenote :=
  rfl

omit [DialectCall d] in
/-- The callback runs' marked world responses are the chosen-rule ones. -/
theorem markedResponse_eq_with :
    markedResponse (d := d) lay names surface access = CallbackRunsWith.markedResponse lay names surface access :=
  rfl

/-- The callback runs from a state are the chosen-rule runs at the dialect's
traced rule. -/
theorem runsFrom_eq_with (mod : Module d) (f : Func d) (args : HVector toType (f.params.map (·.2)))
    (initial : TraceState N (unitsOf lay)) (fuel : Nat) :
    runsFrom lay names ρ items surface access mod f args initial fuel =
      CallbackRunsWith.runsFrom lay names (DialectTrace.traceAt (d := d) lay ρ items).toDialectDenote
        surface access mod f args initial fuel :=
  rfl

/-- The observed callback runs are the chosen-rule observed runs at the
dialect's traced rule. -/
theorem observedRuns_eq_with (μ : Nat → N) (mod : Module d) (f : Func d) :
    observedRuns lay names ρ items surface access μ mod f =
      CallbackRunsWith.observedRuns lay names (DialectTrace.traceAt (d := d) lay ρ items).toDialectDenote
        surface access ρ items μ mod f :=
  rfl

end Koan.CallbackWorld
