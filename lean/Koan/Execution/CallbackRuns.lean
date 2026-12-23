import Koan.Execution.ExternalCallPlaces
import Koan.Execution.Callback
import Koan.Execution.Morphism
import Koan.Execution.TraceDialect
import Koan.Execution.CallbackWorld

/-!
# Whole-program runs with callbacks

A program can suspend inside an external declaration and reenter through a callback. Mapping the operations, frames and declaration responses maps the whole run, including every reentry. Marked runs count instructions while retaining the same callback phases. The public end observation projects the returned values and the reachable memory.
-/

namespace Koan.CallInteraction

variable {d : Dialect} [TyDenote d.Ty] {m n : Type → Type} [Monad m] [Monad n] (φ : MonadMorphism m n)

/-- A morphism which transports each world response and the callback body
also transports the resumed invocation, including all its further requests. -/
theorem exchange_map (sx : CallBoundary d → m (CallResponse d)) (tx : CallBoundary d → n (CallResponse d))
    (hr : ∀ phase, φ.map (sx phase) = tx phase) (bound : Nat)
    (sm : (k : Nat) → k ≤ bound → Func d → List (DVal d) → BodyResult d m)
    (tm : (k : Nat) → k ≤ bound → Func d → List (DVal d) → BodyResult d n)
    (ent : ∀ k h f vs, (φ.except Stuck).map (sm k h f vs) = tm k h f vs) :
    ∀ k h phase, (φ.except Stuck).map (exchange sx bound sm k h phase) = exchange tx bound tm k h phase := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro h phase
    rw [exchange.eq_def, exchange.eq_def (respond := tx)]
    rw [(φ.except Stuck).map_bind, φ.except_lift, hr]
    apply bind_congr; intro how
    cases how with
    | finish vs => exact (φ.except Stuck).map_pure _
    | invoke f vs =>
      rw [(φ.except Stuck).map_bind, ent]
      apply bind_congr; rintro (⟨vs,k'⟩ | _)
      · cases k with
        | zero => exact (φ.except Stuck).map_pure _
        | succ prev => exact ih (min k' prev) (by omega) _ _
      · exact (φ.except Stuck).map_pure _

variable [DecidableEq d.Ty] [DialectSignature d] [DialectCall d] [MonadFrame m] [MonadFrame n]
  [DialectDenote d m] [DialectDenote d n]

theorem runOps_map (ops : φ.MapsDenote (d := d)) (frames : φ.MapsFrame) (sx : Respond d m) (tx : Respond d n)
    (hr : ∀ mod g ts rs phase, φ.map (sx mod g ts rs phase) = tx mod g ts rs phase)
    (mod : Module d) (fuel : Nat) : ∀ f env os,
    (φ.except Stuck).map (Func.runOps (protocol := .ofResponses sx) mod fuel f env os) =
      Func.runOps (protocol := .ofResponses tx) mod fuel f env os := by
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro f env os
    match fuel,os with
    | 0, _ => simp only [Func.runOps, (φ.except Stuck).map_pure]
    | _+1, [] => simp only [Func.runOps, φ.except_liftExcept]
    | n+1, o :: os =>
      have ext (budget : Nat) (hb : budget ≤ n) (g : Name) (ts rs : List d.Ty) (args : List (DVal d))
          (site : List (List Attr)) :
          (φ.except Stuck).map
            (CallInteraction.interactCall
              (fun mod name params args results fuel enter =>
                exchange (sx mod name params results) fuel enter fuel (Nat.le_refl _) (.invoke args))
              mod g ts args rs site budget (fun k _ target vs =>
                Func.callWith (fun g env os => Func.runOps (protocol := .ofResponses sx) mod k g env os)
                  target vs)) =
          CallInteraction.interactCall
              (fun mod name params args results fuel enter =>
                exchange (tx mod name params results) fuel enter fuel (Nat.le_refl _) (.invoke args))
              mod g ts args rs site budget (fun k _ target vs =>
                Func.callWith (fun g env os => Func.runOps (protocol := .ofResponses tx) mod k g env os)
                  target vs) := by
        apply φ.except_interactCall (h := ops.hooks) frames
        · intro mod name params args results fuel enter enter₂ henter
          exact exchange_map φ _ _ (hr _ _ _ _) fuel enter enter₂ henter fuel (Nat.le_refl _)
            (.invoke args)
        · intro k hk target vs
          simp only [φ.except_callWith ops frames, ih k (by omega)]
      simp only [Func.runOps, ofResponses]
      all_goals repeat' first
        | apply bind_congr; intro _
        | split
        | simp (disch := omega) only [(φ.except Stuck).map_bind, (φ.except Stuck).map_pure,
            φ.except_liftExcept, φ.except_lift, φ.except_tailBody ops.hooks frames,
            φ.except_callWith ops frames, ops.denote, ops.exit, ops.pick, ih, ext]

theorem run_map (ops : φ.MapsDenote (d := d)) (frames : φ.MapsFrame) (sx : Respond d m) (tx : Respond d n)
    (hr : ∀ mod g ts rs phase, φ.map (sx mod g ts rs phase) = tx mod g ts rs phase)
    (mod : Module d) (f : Func d) (args : HVector toType (f.params.map (·.2))) (fuel : Nat) :
    (φ.except Stuck).map (f.run (interaction := .ofResponses sx) mod args fuel) =
      f.run (interaction := .ofResponses tx) mod args fuel := by
  simp only [Func.run]
  all_goals repeat' first
    | apply bind_congr; intro _
    | split
    | simp only [(φ.except Stuck).map_bind, (φ.except Stuck).map_pure,
        φ.except_callWith ops frames, runOps_map φ ops frames sx tx hr]

end Koan.CallInteraction

namespace Koan.CallbackWorld

open Memory

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d]
  [DialectCall d] [DialectEffects d] [DialectTrace d] [DialectValidation d]
  [TyRefinement d.Ty] [TyPointers d.Ty] {N : Type} [DecidableEq N]
  (lay : N → MemLayout) (names : Nat → N) (ρ : DialectEffects.Mem d → N) (items : RunItems)

abbrev Acts (d : Dialect) [TyDenote d.Ty] [DialectSignature d] [DialectEffects d] [DialectTrace d] :=
  Phases d (DialectTrace.Event d) (DialectTrace.Answer d)

def inject (a : DialectTrace.Acts d) : List (Acts d) := [⟨.inl a.event, .inl a.answer⟩]

@[instance_reducible] def tracedOps : DialectDenote d (TraceM (Acts d) (TraceState N (unitsOf lay))) :=
  let ops := DialectTrace.traceAt (d := d) lay ρ items
  { denote := fun o args => TraceM.mapActs inject (ops.denote o args)
    exit := fun o args => TraceM.mapActs inject (ops.exit o args)
    pick := fun o good args => TraceM.mapActs inject (ops.pick o good args)
    resultSlot := fun as t => TraceM.mapActs inject (ops.resultSlot as t)
    enterArg := fun as t x => TraceM.mapActs inject (ops.enterArg as t x)
    leaveResult := fun as t slot x => TraceM.mapActs inject (ops.leaveResult as t slot x) }

/-- Mark the evaluator step spent by an instruction or an initial external
call. Resuming the same suspended call adds its response phase without
charging that original instruction a second time. -/
def mark {A σ α : Type} (tick : Bool) (x : TraceM A σ α) : TraceM (Step A) σ α :=
  let acts := TraceM.mapActs (fun a => [.act a]) x
  if tick then TraceM.tick >>= fun _ => acts else acts

theorem erase_mark {A σ α : Type} (tick : Bool) (x : TraceM A σ α) :
    TraceM.mapActs Step.acts (mark tick x) = x := by
  have htick : TraceM.mapActs (σ := σ) (A := Step A) Step.acts TraceM.tick = pure () := by
    funext s e
    exact propext ⟨fun ⟨_, h, he⟩ => by cases (h : _ = _); exact he, fun h => ⟨_, rfl, h⟩⟩
  cases tick <;> simp only [mark, Bool.false_eq_true, ite_false, ite_true]
  · rw [TraceM.mapActs_mapActs]; exact TraceM.mapActs_singleton x
  · rw [TraceM.mapActs_bind, htick, TraceM.pure_bind, TraceM.mapActs_mapActs]; exact TraceM.mapActs_singleton x

@[instance_reducible] def markedOps : DialectDenote d (TraceM (Step (Acts d)) (TraceState N (unitsOf lay))) :=
  let ops := tracedOps (d := d) lay ρ items
  { denote := fun o args => mark true (ops.denote o args)
    exit := fun o args => mark true (ops.exit o args)
    pick := fun o good args => mark true (ops.pick o good args)
    resultSlot := fun as t => mark false (ops.resultSlot as t)
    enterArg := fun as t x => mark false (ops.enterArg as t x)
    leaveResult := fun as t slot x => mark false (ops.leaveResult as t slot x) }

variable (surface : Surface d (DialectTrace.Event d) (DialectTrace.Answer d)) (access : Permissions d)

def markedResponse : Respond d (TraceM (Step (Acts d)) (TraceState N (unitsOf lay))) :=
  fun M name params results phase => mark (match phase with | .invoke _ => true | .returned _ => false)
    (respond surface access names M name params results phase)

/-- Whole function equality after erasing all timing marks, including marks
inside every callback body and its nested declarations. -/
theorem erase (mod : Module d) (f : Func d) (args : HVector toType (f.params.map (·.2))) (fuel : Nat) :
    letI := tracedOps (d := d) lay ρ items
    letI := markedOps (d := d) lay ρ items
    ((MonadMorphism.mapActs (TraceState N (unitsOf lay)) Step.acts).except Stuck).map
      (f.run (interaction := .ofResponses (markedResponse lay names surface access)) mod args fuel) =
      f.run (interaction := .ofResponses (respond surface access names)) mod args fuel := by
  letI := tracedOps (d := d) lay ρ items
  letI := markedOps (d := d) lay ρ items
  let φ := MonadMorphism.mapActs (TraceState N (unitsOf lay)) (@Step.acts (Acts d))
  have hm : φ.MapsDenote (d := d) :=
    ⟨fun _ _ => erase_mark true _, fun _ _ => erase_mark true _, fun _ _ _ => erase_mark true _,
      fun _ _ => erase_mark false _, fun _ _ _ => erase_mark false _,
      fun _ _ _ _ => erase_mark false _⟩
  apply CallInteraction.run_map φ hm (MonadMorphism.mapActs_mapsFrame _) _ _ _ mod f args fuel
  intro M g ts rs phase
  exact erase_mark _ _

/-- The budget-indexed relational runs of a function from any traced
state at the every-world callback protocol. The observation includes all
internal steps needed to distinguish silent and reactive divergence. -/
def runsFrom (mod : Module d) (f : Func d) (args : HVector toType (f.params.map (·.2)))
    (initial : TraceState N (unitsOf lay)) (fuel : Nat) :=
  letI := markedOps (d := d) lay ρ items
  (f.run (interaction := .ofResponses (markedResponse lay names surface access)) mod args fuel).run initial

def observedRuns (μ : Nat → N) (mod : Module d) (f : Func d) :
    FuncTraceRuns (HVector toType (f.params.map (·.2))) (Acts d) (ObservedEnd (unitsOf lay) μ (List (DVal d))) :=
  fun args fuel e => ∃ out,
    runsFrom lay names ρ items surface access mod f args (TraceState.init (RunItems.start d lay ρ items)) fuel out ∧
      e = out.map fun p => (p.2.2.endOf μ .ignore (items.globalRoots d ρ) p.1,p.2.1)

end Koan.CallbackWorld
