import Koan.Execution.CallbackHooks
import Koan.Execution.TraceHooksLift

/-!
# Hooks lifted from memory in a run with callbacks

A run with callbacks marks what a dialect's traced layer does at the places
of a signature as showing nothing. Where the traced layer lifts a rule with
memory there (`TraceHooksLift`), the run with callbacks lifts the same rule
(`TraceHooksLift.marked`): a lift shows no act to mark. So such hooks meet
what the theorems on runs with callbacks ask of them when their rules with
memory are monotone (`CallbackHooksLaws.ofLift`), as the core's `byval` and
`sret` copies are (#53).
-/

namespace Koan.CallbackWorld

open Memory

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectEffects d] [DialectMemDenote d] [DialectTrace d]
  {N : Type} [DecidableEq N] (lay : N → MemLayout) (ρ : DialectEffects.Mem d → N) (items : RunItems)

omit [DecidableEq N] in
/-- A computation with memory, lifted onto the traced state, its acts mapped
and marked as showing nothing, is the lift: it shows no act. -/
theorem mark_mapActs_liftMem {A B α : Type} {w : N → Nat} (g : A → List B)
    (c : StateT (Memories N w) SetM α) :
    mark false (TraceM.mapActs g (TraceM.liftMem c)) = TraceM.liftMem c :=
  (congrArg (mark false) (TraceM.mapActs_liftMem g c)).trans (TraceM.mapActs_liftMem _ c)

omit [DecidableEq d.Ty] [DialectCall d] in
/-- Hooks lifted from memory in the traced layer are lifted from memory in a
run with callbacks too. -/
theorem TraceHooksLift.marked (hl : TraceHooksLift d) :
    letI := DialectMemDenote.denoteAt (d := d) lay ρ items
    letI := markedOps (d := d) lay ρ items
    HooksRelated d (m := StateT (Memories N (unitsOf lay)) SetM)
      (n := TraceM (Step (Acts d)) (TraceState N (unitsOf lay)))
      fun c c' => c' = TraceM.liftMem c :=
  letI := DialectMemDenote.denoteAt (d := d) lay ρ items
  letI := DialectTrace.traceAt (d := d) lay ρ items
  have h := hl lay ρ items
  letI := markedOps (d := d) lay ρ items
  ⟨fun as t => (congrArg (fun x => mark false (TraceM.mapActs inject x)) (h.resultSlot as t)).trans
      (mark_mapActs_liftMem _ _),
    fun as t x => (congrArg (fun y => mark false (TraceM.mapActs inject y)) (h.enterArg as t x)).trans
      (mark_mapActs_liftMem _ _),
    fun as t s x =>
      (congrArg (fun y => mark false (TraceM.mapActs inject y)) (h.leaveResult as t s x)).trans
        (mark_mapActs_liftMem _ _)⟩

omit [DecidableEq d.Ty] [DialectCall d] in
variable [TyRefinement d.Ty] in
/-- Hooks lifted from memory meet what the theorems on runs with callbacks
ask of them when their rules with memory are monotone: they show nothing,
and they are monotone. -/
theorem CallbackHooksLaws.ofLift (hl : TraceHooksLift d) (hm : MemHooksMonotone d) :
    CallbackHooksLaws lay ρ items :=
  letI := DialectMemDenote.denoteAt (d := d) lay ρ items
  letI := markedOps (d := d) lay ρ items
  have h := TraceHooksLift.marked lay ρ items hl
  have m := hm lay ρ items
  ⟨⟨fun as t => h.resultSlot as t ▸ Silent.liftMem _,
      fun as t x => h.enterArg as t x ▸ Silent.liftMem _,
      fun as t s x => h.leaveResult as t s x ▸ Silent.liftMem _⟩,
    ⟨fun as t => by rw [h.resultSlot as t]; exact TraceRefinedBy.liftMem (m.1 as t),
      fun as t x x' hx => by
        rw [h.enterArg as t x, h.enterArg as t x']
        exact TraceRefinedBy.liftMem (m.2.1 as t x x' hx),
      fun as t s x x' hx => by
        rw [h.leaveResult as t s x, h.leaveResult as t s x']
        exact TraceRefinedBy.liftMem (m.2.2 as t s x x' hx)⟩⟩

end Koan.CallbackWorld
