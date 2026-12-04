import Koan.Core.ExtCallRule
import Koan.Core.FloatAccess

/-!
# Volatile memory access

Checking the access uses the same layout, alignment, allocation and permission
rules as an ordinary load or store. A fault is UB before any event. A valid
load asks for one value of its type and translates any world handle in it. A
valid store writes the ordinary encoding, hands out the pointers in its value
and records the projected location and value. Each successful access consumes
one answer. Neither accepts actions on other memory.
-/

namespace Koan.Core

open Memory

/-- After checking the pointer and the access, a volatile operation either
faults or offers one request. A well-formed answer determines its result and
next state. An inadmissible answer gives no outcome. -/
inductive VolatileStep (σ α : Type) where
  | fault (reason : String)
  | ask (event : Event) (resume : Reply × List WorldAct → Option (α × σ))

/-- The trace semantics of a checked access, with all admissible answers. -/
def VolatileStep.run {σ α : Type} (access : σ → VolatileStep σ α) :
    TraceM (Act Event (Reply × List WorldAct)) σ α :=
  fun s e => match access s with
    | .fault r => e = .error (r, [])
    | .ask ev k => ∃ a v s', k a = some (v, s') ∧ e = .ok (v, [⟨ev, a⟩], s')

/-- Execute one checked access against the next scripted answer. A fault
needs no answer. A successful access consumes one, including an empty reply
for a store. A missing or malformed answer does not fit the run. -/
def VolatileStep.atAnswer {σ α : Type} (step : VolatileStep σ α) (ans : Option (Reply × List WorldAct)) :
    Option (TraceEnd (Act Event (Reply × List WorldAct)) σ α) :=
  match step with
  | .fault r => some (.error (r, []))
  | .ask ev k => do
    let a ← ans
    let (v, s') ← k a
    return .ok (v, [⟨ev, a⟩], s')

/-- The traced rule gives exactly the outcomes available with a scripted
answer. A fault can occur before the script gives any answer. -/
theorem VolatileStep.run_iff_atAnswer {σ α : Type} (access : σ → VolatileStep σ α) {s e} :
    VolatileStep.run access s e ↔ ∃ ans, (access s).atAnswer ans = some e := by
  cases hs : access s with
  | fault r =>
    simp only [VolatileStep.run, hs, atAnswer, Option.some.injEq, exists_const]
    exact eq_comm
  | ask ev k =>
    simp only [VolatileStep.run, hs]
    constructor
    · rintro ⟨a, v, s', hk, rfl⟩
      exact ⟨some a, by simp [atAnswer, hk]⟩
    · rintro ⟨ans, h⟩
      cases ans with
      | none => cases h
      | some a =>
        cases hk : k a with
        | none => simp [atAnswer, hk] at h
        | some x =>
          obtain ⟨v, t⟩ := x
          simp [atAnswer, hk] at h
          exact ⟨a, v, t, hk, h.symm⟩

/-- At a fixed world, a successful volatile access has at most one result. -/
theorem VolatileStep.finite {σ α : Type} (access : σ → VolatileStep σ α) :
    TraceFinitelyMany (VolatileStep.run access) := by
  intro s ans
  cases h : access s with
  | fault r =>
    refine ⟨[], fun v t s' he _ => ?_⟩
    simp [VolatileStep.run, h] at he
  | ask ev k =>
    refine ⟨((ans 0).bind fun a => (k a).map fun (v, s') => (v, [⟨ev, a⟩], s')).toList, ?_⟩
    intro v t s' he agrees
    simp only [VolatileStep.run, h] at he
    obtain ⟨a, v', s'', hk, he⟩ := he
    cases he
    simp [agrees 0 _ rfl, hk]

variable {N : Type} [DecidableEq N] (lay : N → MemLayout) (μ : Nat → N)

/-- Read a volatile load's exact singleton reply using the same handle
translation as an external call. The reply grants no world actions. -/
def readVolatileReply {w : N → Nat} (s : TraceState N w) (t : Ty) :
    Reply × List WorldAct → Option (HVector toType [t])
  | (r, []) => do
    let [⟨u, v⟩] ← readReply μ s [t] r | none
    if h : u = t then some (.cons (h ▸ v) .nil) else none
  | _ => none

/-- Check the actual load. Its bytes decide whether it faults. On success
the world supplies the value and the traced state keeps its memory. -/
def volatileLoadStep (n : Nat) (t : Ty) (align : Option Nat) (ptr : PoisonOr Pointer)
    (s : TraceState N (unitsOf lay)) : VolatileStep (TraceState N (unitsOf lay)) (HVector toType [t]) :=
  match ptr with
  | .poison => .fault poisonPointer
  | .value p =>
    let shape := allocaShape lay μ t 1 align n
    match s.mem.load (μ n) p shape.1 shape.2 with
    | .error f => .fault f.reason
    | .ok _ => .ask (Event.ofVolatileLoad μ s n p t) fun a =>
      (readVolatileReply μ s t a).map (·, s)

/-- Encode the stored value in the destination memory using the ordinary
integer, float or pointer encoding for its type. -/
def volatileStoreUnits (n : Nat) : (v : DVal CoreDialect) → List (MemUnit (lay (μ n)).unit)
  | ⟨.int _, v⟩ => storeUnits (lay (μ n)) v
  | ⟨.float _ _, v⟩ => storeUnits (lay (μ n)) v
  | ⟨.ptr m, v⟩ => storePtrUnits lay μ m n v

/-- Perform the checked store. Only the empty answer fits, and the next
state contains the written memory and the handles granted by the value. -/
def volatileStoreStep (n : Nat) (v : DVal CoreDialect) (align : Option Nat) (ptr : PoisonOr Pointer)
    (s : TraceState N (unitsOf lay)) : VolatileStep (TraceState N (unitsOf lay)) (HVector toType ([] : List Ty)) :=
  match ptr with
  | .poison => .fault poisonStorePointer
  | .value p =>
    let al := align.getD (v.1.defaultAlign lay μ n)
    match s.mem.store (μ n) p (volatileStoreUnits lay μ n v) al with
    | .error f => .fault f.reason
    | .ok mem =>
      let (act, next) := volatileStoreAct μ s n p v
      .ask act.event fun
        | ([], []) => some (.nil, { next with mem })
        | _ => none

end Koan.Core
