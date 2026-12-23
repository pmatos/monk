import Koan.Execution.TraceHooksLaws
import Koan.Execution.TraceObligationLaws
import Koan.Execution.MemoryOpRefine
import Koan.Execution.MemoryFinite
import Koan.Execution.TraceMemPaths

/-!
# Hooks lifted from memory to the traced layer

A dialect's traced layer may run what a call does at the places of a
signature by lifting its rule with memory onto the memories of the traced
state (`TraceHooksLift`), as the core does for its `byval` and `sret`
copies (#53), whatever its ops do in the world. The lift shows nothing and
keeps what escaped, so the laws that the traced theorems ask of the hooks
follow from those with memory (`TraceHooksLaws.ofLift`): the lift shows
nothing, has finitely many outcomes when the rule with memory has, and is
monotone when it is. A place that does the default with memory does it in
the traced layer too (`TraceHooksDefaultOn.ofLift`), as a black box that a
tail call reaches needs (#293), and a world-free result with memory has a
matching silent path in the traced layer (`HooksFollowMem.ofLift`).
-/

namespace Koan

open Memory

/-- Mapping the acts of a computation of the state layer, lifted onto the
memories of the traced state, changes nothing: it shows no act. -/
theorem TraceM.mapActs_liftMem {Mem : Type} {unit : Mem → Nat} {A B α : Type} (g : A → List B)
    (x : StateT (Memories Mem unit) SetM α) :
    TraceM.mapActs g (TraceM.liftMem (A := A) x) = TraceM.liftMem x := by
  funext s e
  apply propext
  constructor
  · rintro ⟨e', (⟨a, S', hx, rfl⟩ | ⟨r, hx, rfl⟩), rfl⟩
    · exact .inl ⟨a, S', hx, rfl⟩
    · exact .inr ⟨r, hx, rfl⟩
  · rintro (⟨a, S', hx, rfl⟩ | ⟨r, hx, rfl⟩)
    · exact ⟨_, .inl ⟨a, S', hx, rfl⟩, rfl⟩
    · exact ⟨_, .inr ⟨r, hx, rfl⟩, rfl⟩

variable (d : Dialect) [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectEffects d] [DialectMemDenote d] [DialectTrace d] [TyRefinement d.Ty]

/-- What a call does at each place of a signature in the dialect's traced
layer is its rule with memory, lifted onto the memories of the traced
state, wherever a run names its memories. -/
def TraceHooksLift : Prop :=
  ∀ {N : Type} [DecidableEq N] (lay : N → MemLayout) (ρ : DialectEffects.Mem d → N)
    (L : RunItems),
    letI := DialectMemDenote.denoteAt (d := d) lay ρ L
    letI := DialectTrace.traceAt (d := d) lay ρ L
    HooksRelated d (m := StateT (Memories N (unitsOf lay)) SetM)
      (n := TraceM (DialectTrace.Acts d) (TraceState N (unitsOf lay)))
      fun c c' => c' = TraceM.liftMem c

variable {d}

omit [TyRefinement d.Ty] in
/-- A dialect whose rules in the traced layer are its rules with memory,
lifted, lifts its hooks. -/
theorem TraceHooksLift.of_liftsMem [LiftsMem d] : TraceHooksLift d := fun lay ρ L =>
  letI := DialectMemDenote.denoteAt (d := d) lay ρ L
  letI := DialectTrace.traceAt (d := d) lay ρ L
  have hl := LiftsMem.lifts (d := d) lay ρ L
  ⟨fun as t => (hl.resultSlot as t).symm, fun as t x => (hl.enterArg as t x).symm,
    fun as t s x => (hl.leaveResult as t s x).symm⟩

omit [DecidableEq d.Ty] [DialectCall d] [TyRefinement d.Ty] in
/-- A computation with memory, lifted onto the traced state, shows nothing. -/
theorem Silent.liftMem {A α N : Type} {w : N → Nat} (c : StateT (Memories N w) SetM α) :
    Silent (TraceM.liftMem (A := A) c) := by
  rintro s e (⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩) <;> rfl

omit [DecidableEq d.Ty] [DialectCall d] [TyRefinement d.Ty] in
/-- Hooks lifted from memory show nothing. -/
theorem TraceHooksSilent.ofLift (hl : TraceHooksLift d) : TraceHooksSilent d := fun lay ρ L =>
  letI := DialectMemDenote.denoteAt (d := d) lay ρ L
  letI := DialectTrace.traceAt (d := d) lay ρ L
  have h := hl lay ρ L
  ⟨fun as t => h.resultSlot as t ▸ Silent.liftMem _,
    fun as t x => h.enterArg as t x ▸ Silent.liftMem _,
    fun as t s x => h.leaveResult as t s x ▸ Silent.liftMem _⟩

omit [DecidableEq d.Ty] [DialectCall d] [TyRefinement d.Ty] in
/-- Hooks lifted from memory have finitely many outcomes in the traced
layer, given the world's answers, when they have finitely many with
memory. -/
theorem TraceHooksFinite.ofLift (hl : TraceHooksLift d)
    (hf : ∀ {N : Type} [DecidableEq N] (lay : N → MemLayout) (ρ : DialectEffects.Mem d → N)
      (L : RunItems), letI := DialectMemDenote.denoteAt (d := d) lay ρ L
      HooksFinite (Memories N (unitsOf lay)) d) :
    TraceHooksFinite d := fun lay ρ L =>
  letI := DialectMemDenote.denoteAt (d := d) lay ρ L
  letI := DialectTrace.traceAt (d := d) lay ρ L
  have h := hl lay ρ L
  have f := hf lay ρ L
  ⟨fun as t => h.resultSlot as t ▸ FinitelyMany.liftMem (f.1 as t),
    fun as t x => h.enterArg as t x ▸ FinitelyMany.liftMem (f.2.1 as t x),
    fun as t s x => h.leaveResult as t s x ▸ FinitelyMany.liftMem (f.2.2 as t s x)⟩

omit [DecidableEq d.Ty] [DialectCall d] in
/-- Hooks lifted from memory are monotone in the traced layer when they are
monotone with memory. -/
theorem TraceHooksMonotone.ofLift (hl : TraceHooksLift d) (hm : MemHooksMonotone d) :
    TraceHooksMonotone d := fun lay ρ L =>
  letI := DialectMemDenote.denoteAt (d := d) lay ρ L
  letI := DialectTrace.traceAt (d := d) lay ρ L
  have h := hl lay ρ L
  have m := hm lay ρ L
  ⟨fun as t => by rw [h.resultSlot as t]; exact TraceRefinedBy.liftMem (m.1 as t),
    fun as t x x' hx => by
      rw [h.enterArg as t x, h.enterArg as t x']
      exact TraceRefinedBy.liftMem (m.2.1 as t x x' hx),
    fun as t s x x' hx => by
      rw [h.leaveResult as t s x, h.leaveResult as t s x']
      exact TraceRefinedBy.liftMem (m.2.2 as t s x x' hx)⟩

omit [DecidableEq d.Ty] [DialectCall d] in
/-- Hooks lifted from memory meet the laws that the traced theorems ask,
when they are monotone and have finitely many outcomes with memory. -/
theorem TraceHooksLaws.ofLift (hl : TraceHooksLift d) (hm : MemHooksMonotone d)
    (hf : ∀ {N : Type} [DecidableEq N] (lay : N → MemLayout) (ρ : DialectEffects.Mem d → N)
      (L : RunItems), letI := DialectMemDenote.denoteAt (d := d) lay ρ L
      HooksFinite (Memories N (unitsOf lay)) d) :
    TraceHooksLaws d :=
  ⟨TraceHooksSilent.ofLift hl, TraceHooksFinite.ofLift hl hf, TraceHooksMonotone.ofLift hl hm⟩

omit [DialectCall d] [TyRefinement d.Ty] in
/-- Hooks lifted from memory do the default in the traced layer at the
places of the functions of a list where they do with memory. -/
theorem TraceHooksDefaultOn.ofLift (hl : TraceHooksLift d) {fs : List (Func d)}
    (hd : MemHooksDefaultOn fs) : TraceHooksDefaultOn fs := fun lay ρ L =>
  letI := DialectMemDenote.denoteAt (d := d) lay ρ L
  letI := DialectTrace.traceAt (d := d) lay ρ L
  have h := hl lay ρ L
  fun g hg =>
    have e := hd lay ρ L g hg
    ⟨fun as ha t => by rw [h.resultSlot as t, e.resultSlot as ha t]; exact TraceM.liftMem_pure _,
      fun as ha t x => by rw [h.enterArg as t x, e.enterArg as ha t x]; exact TraceM.liftMem_pure _,
      fun as ha t s x => by
        rw [h.leaveResult as t s x, e.leaveResult as ha t s x]; exact TraceM.liftMem_pure _⟩

omit [DecidableEq d.Ty] [DialectCall d] [TyRefinement d.Ty] in
/-- Hooks lifted from memory have, for each world-free result with memory, a
matching silent path in the traced layer. -/
theorem HooksFollowMem.ofLift (hl : TraceHooksLift d) {N : Type} [DecidableEq N]
    (lay : N → MemLayout) (ρ : DialectEffects.Mem d → N) (L : RunItems) :
    HooksFollowMem (d := d) lay ρ L :=
  letI := DialectMemDenote.denoteAt (d := d) lay ρ L
  letI := DialectTrace.traceAt (d := d) lay ρ L
  have h := hl lay ρ L
  ⟨fun as t => h.resultSlot as t ▸ MemoryTrace.FollowsMem.liftMem _,
    fun as t x => h.enterArg as t x ▸ MemoryTrace.FollowsMem.liftMem _,
    fun as t s x => h.leaveResult as t s x ▸ MemoryTrace.FollowsMem.liftMem _⟩

end Koan
