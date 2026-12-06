import Koan.Core.AsmRequest
import Koan.Core.Observe
import Koan.Execution.TraceEscape
import Koan.Execution.TraceSeen

/-!
# The core's events

A run of the core shows an ordered trace of events (ADR-2026-11-09-1540).
The core represents calls to external declarations, volatile loads and
stores, and observable inline assembly. An event asks the world a question. The event and its answer form
one act at one position in the trace.

An external call shows, as the world sees them (`Koan.Execution.TraceSeen`):

* the symbol of the declaration it calls;
* its arguments, each pointer naming its allocation by its handle, and a
  pointer into an allocation that the world cannot name, such as a
  dangling one, as poison;
* the units of every escaped allocation, by handle, after the call has let
  escape each allocation that its pointer arguments, or the allocations
  that already escaped, reach, since outside code can read memory that
  escaped earlier. The human ruled this on 2026-11-20, on #51.

The world answers it with the call's results, each pointer naming its
allocation by its handle, and with its actions on escaped memory, which
`TraceM.ask` takes.

A volatile access shows the memory number and the location as the world
sees it. Accessing a location gives the world no handle to it. A load asks
for a value of its result type. Its act records the value the world
supplies. A store shows the value it writes. Pointers in that value escape
before the event is projected. A store receives an empty reply. Neither
access grants the world actions on other memory.

An observable assembly instruction shows its request (`Koan.Core.AsmRequest`):
its block, operands, result types and the readable units, by handle.

Events refine at matching kinds. Symbols, memory numbers and requested
types agree. The observed locations, arguments, values and units refine as
values do, poison by any value (the human's ruling of 2026-11-18 on
pmatos/funk#233). The answer to an act is the same on both sides.

The run hands a call to a declaration to the core's external-call rule,
which shows this event (the human's ruling of 2026-11-21 on #51, Q1). The
installed rule reads its reply and memory actions in the traced state
(`Koan.Core.ExtCallRule`, `Koan.Core.Trace`).
-/

namespace Koan.Core

open Memory

/-- What the core shows the world before its answer. Locations and pointer
values already name allocations by handle. -/
inductive Event where
  | call (callee : Name) (args : List (DVal CoreDialect)) (seen : List (List WUnit))
  | volatileLoad (mem : Nat) (loc : PoisonOr Pointer) (ty : Ty)
  | volatileStore (mem : Nat) (loc : PoisonOr Pointer) (value : DVal CoreDialect)
  | asm (request : AsmRequest)

/-- The values the world supplies, with pointers named by handle. A call
receives its results, a volatile load one value, and a volatile store none. -/
abbrev Reply : Type := List (DVal CoreDialect)

/-- Event kinds agree. A call compares its symbol, arguments and units.
A volatile access compares its memory and observed location, and its load
type or stored value. Assembly compares its requests. -/
def Event.IsRefinedBy : Event → Event → Prop
  | .call g args seen, .call g' args' seen' => g = g' ∧ args ⊑ args' ∧ seen ⊑ seen'
  | .volatileLoad n p t, .volatileLoad n' q t' => n = n' ∧ p ⊑ q ∧ t = t'
  | .volatileStore n p v, .volatileStore n' q v' => n = n' ∧ p ⊑ q ∧ v ⊑ v'
  | .asm a, .asm b => a.IsRefinedBy b
  | _, _ => False

instance : HRefinement Event Event := ⟨Event.IsRefinedBy⟩

/-- Refinement of events is reflexive. -/
theorem Event.isRefinedBy_refl : ∀ ev : Event, ev ⊑ ev
  | .call .. => ⟨rfl, List.isRefinedBy_refl
    (fun (v : DVal CoreDialect) => (⟨rfl, Ty.isRefinedBy_refl v.2⟩ : v ⊑ v)) _,
    List.isRefinedBy_refl (List.isRefinedBy_refl WUnit.isRefinedBy_refl) _⟩
  | .volatileLoad _ p _ => ⟨rfl, PoisonOr.isRefinedBy_refl p, rfl⟩
  | .volatileStore _ p v => ⟨rfl, PoisonOr.isRefinedBy_refl p, ⟨rfl, Ty.isRefinedBy_refl v.2⟩⟩
  | .asm a => a.isRefinedBy_refl

/-- Refinement of events is transitive. -/
theorem Event.isRefinedBy_trans {e₁ e₂ e₃ : Event} (h : e₁ ⊑ e₂) (h' : e₂ ⊑ e₃) : e₁ ⊑ e₃ := by
  cases e₁ <;> cases e₂ <;> cases e₃ <;>
    first | exact False.elim h | exact False.elim h' | exact AsmRequest.isRefinedBy_trans h h' | skip
  · exact ⟨h.1.trans h'.1,
      List.isRefinedBy_trans (DVal.isRefinedBy_trans (d := CoreDialect) Ty.isRefinedBy_trans) h.2.1 h'.2.1,
      List.isRefinedBy_trans (List.isRefinedBy_trans WUnit.isRefinedBy_trans) h.2.2 h'.2.2⟩
  · exact ⟨h.1.trans h'.1, PoisonOr.isRefinedBy_trans h.2.1 h'.2.1, h.2.2.trans h'.2.2⟩
  · exact ⟨h.1.trans h'.1, PoisonOr.isRefinedBy_trans h.2.1 h'.2.1,
      DVal.isRefinedBy_trans (d := CoreDialect) Ty.isRefinedBy_trans h.2.2 h'.2.2⟩

variable {N : Type} [DecidableEq N] {w : N → Nat} (μ : Nat → N)

/-- The event that an external call of the declaration `g` on the arguments
`args` shows from the traced state `s`, once it has let escape what it
reaches: the symbol, the arguments and the units of the escaped
allocations, as the world sees them. -/
def Event.ofCall (s : TraceState N w) (g : Name) (args : List (DVal CoreDialect)) : Event :=
  .call g (s.worldVal μ args) (s.seen μ)

/-- From traced states that refine each other, an external call on arguments
that refine others shows an event that refines the other's. -/
theorem Event.ofCall_isRefinedBy {s s' : TraceState N w} (h : s ⊑ s') (g : Name)
    {args args' : List (DVal CoreDialect)} (ha : args ⊑ args') :
    Event.ofCall μ s g args ⊑ Event.ofCall μ s' g args' :=
  ⟨rfl, TraceState.worldVal_isRefinedBy h ha, TraceState.seen_isRefinedBy h⟩

/-- The request of a volatile load. Looking at its location leaves the
escaped list alone. -/
def Event.ofVolatileLoad (s : TraceState N w) (n : Nat) (p : Pointer) (t : Ty) : Event :=
  .volatileLoad n (PoisonOr.mapPtr (s.worldPtr μ) n (.value p)) t

/-- A completed volatile load records the world's answer at the requested
type. Pointers in the answer already use world handles. -/
def volatileLoadAct (s : TraceState N w) (n : Nat) (p : Pointer) (t : Ty) (answer : ⟦t⟧) :
    Act Event (Reply × List WorldAct) :=
  ⟨Event.ofVolatileLoad μ s n p t, ([⟨t, answer⟩], [])⟩

/-- A volatile store hands out the pointers in its stored value. The
location and value are then projected using the resulting handles. The
returned state keeps those handles for subsequent events. Constructing the
act leaves the memory write to the execution rule. -/
def volatileStoreAct (s : TraceState N w) (n : Nat) (p : Pointer) (v : DVal CoreDialect) :
    Act Event (Reply × List WorldAct) × TraceState N w :=
  let next := s.escapePtrs μ (HasPtrs.ptrs v)
  (⟨.volatileStore n (PoisonOr.mapPtr (next.worldPtr μ) n (.value p)) (next.worldVal μ v),
    ([], [])⟩, next)

/-- Projecting a volatile store extends the handles without changing memory. -/
theorem volatileStoreAct_mem (s : TraceState N w) (n : Nat) (p : Pointer) (v : DVal CoreDialect) :
    (volatileStoreAct μ s n p v).2.mem = s.mem :=
  TraceState.escapePtrs_mem μ (HasPtrs.ptrs v) s

/-- The same volatile load request in refining states shows refining events. -/
theorem Event.ofVolatileLoad_isRefinedBy {s s' : TraceState N w} (h : s ⊑ s') (n : Nat)
    (p : Pointer) (t : Ty) : Event.ofVolatileLoad μ s n p t ⊑ Event.ofVolatileLoad μ s' n p t := by
  unfold Event.ofVolatileLoad
  rw [TraceState.worldPtr_eq h]
  exact Event.isRefinedBy_refl _

/-- Refining volatile loads receive the very same world answer. -/
theorem volatileLoadAct_isRefinedBy {s s' : TraceState N w} (h : s ⊑ s') (n : Nat) (p : Pointer)
    (t : Ty) (answer : ⟦t⟧) : volatileLoadAct μ s n p t answer ⊑ volatileLoadAct μ s' n p t answer :=
  ⟨Event.ofVolatileLoad_isRefinedBy μ h n p t, rfl⟩

/-- Refining stores at the same address give refining acts and states when
the stored values hand out the same handles. -/
theorem volatileStoreAct_isRefinedBy {s s' : TraceState N w} (h : s ⊑ s') (n : Nat) (p : Pointer)
    {v v' : DVal CoreDialect} (hv : v ⊑ v')
    (handles : (s.escapePtrs μ (HasPtrs.ptrs v)).escaped = (s'.escapePtrs μ (HasPtrs.ptrs v')).escaped) :
    (volatileStoreAct μ s n p v).1 ⊑ (volatileStoreAct μ s' n p v').1 ∧
    (volatileStoreAct μ s n p v).2 ⊑ (volatileStoreAct μ s' n p v').2 := by
  have hn : s.escapePtrs μ (HasPtrs.ptrs v) ⊑ s'.escapePtrs μ (HasPtrs.ptrs v') :=
    ⟨by simpa only [TraceState.escapePtrs_mem] using h.1, handles⟩
  refine ⟨⟨⟨rfl, ?_, TraceState.worldVal_isRefinedBy hn hv⟩, rfl⟩, hn⟩
  change PoisonOr.mapPtr _ _ _ ⊑ PoisonOr.mapPtr _ _ _
  rw [TraceState.worldPtr_eq hn]
  exact PoisonOr.isRefinedBy_refl _

end Koan.Core
