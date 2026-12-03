import Koan.Core.AsmReply

/-!
# Requests and answers for inline assembly

An assembly instruction has access to the allocations which have escaped and
the allocations reachable from its pointer operands. Its declared effects
further limit reads and actions on those allocations. A temporary view can
give a private operand a handle without giving that handle to later events.
-/

namespace Koan.Core

open Memory

variable {N : Type} [DecidableEq N] {w : N → Nat} (μ : Nat → N)

/-- Whether the effect on numbered memories includes this actual memory.
Different numbers can stand for the same memory in an abstract run. -/
def asmMayAccess (ms : MemSet Nat) (x : N) : Bool :=
  match ms with
  | .every => true
  | .these ns => ns.any fun n => μ n == x

/-- Follow stored pointers only in memories the block can actually read.
Otherwise a change in an unread allocation could change the visible set
of a different memory and hence the block's answer. -/
def asmReach (ms : MemSet Nat) (s : TraceState N w) (k : Nat) : TraceState N w :=
  if h : k < s.escaped.length then
    let (x, a) := s.escaped[k]
    let qs := if asmMayAccess μ ms x then s.ptrsIn x a else []
    asmReach ms (s.escapePtrs μ qs) (k + 1)
  else s
termination_by (s.unescaped, s.escaped.length - k)
decreasing_by
  rcases TraceState.escapePtrs_cases μ _ s with h' | h'
  · rw [h']
    exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.left _ _ h'

/-- The state through which this block sees its pointer operands and any
already escaped memory. Both wide and narrow declarations use the same
deterministic handle order. -/
def asmView (ms : MemSet Nat) (s : TraceState N w) (args : List (DVal CoreDialect)) :
    TraceState N w :=
  asmReach μ ms (s.escapePtrs μ (HasPtrs.ptrs args)) 0

theorem asmReach_mem (ms : MemSet Nat) (s : TraceState N w) (k : Nat) :
    (asmReach μ ms s k).mem = s.mem := by
  induction s, k using asmReach.induct μ ms with
  | case1 s k h x a hp qs ih =>
    rw [asmReach, dite_eq_left h, hp]
    exact ih.trans (TraceState.escapePtrs_mem μ _ s)
  | case2 s k h => rw [asmReach, dite_eq_right h]

theorem asmView_mem (ms : MemSet Nat) (s : TraceState N w) (args : List (DVal CoreDialect)) :
    (asmView μ ms s args).mem = s.mem :=
  (asmReach_mem μ ms _ 0).trans (TraceState.escapePtrs_mem μ _ s)

/-- A permitted destination must contain a mutable unit. An allocation
made by this answer was live when made, even if a later action freed it. -/
def asmWritable (writes : MemSet Nat) (mem : Memories N w) (allocatedHere : Bool)
    (p : N × AllocId) : Bool :=
  asmMayAccess μ writes p.1 && ((mem.mem p.1).blocks[p.2]?).any fun b =>
    (allocatedHere || b.live) && !b.const && !b.units.isEmpty

/-- Assembly contributes its pointer operands to the persistent escape list
when it can expose them in an event or can write a live, writable escaped
allocation at some point in its response. The entry view's temporary
operand handles cannot bootstrap their own escape. -/
def asmEscapes (effects : Effects Nat) (start after : TraceState N w) (fresh : List (N × AllocId)) : Bool :=
  effects.observable || match effects.writes with
    | .these [] => false
    | writes => start.escaped.any (asmWritable μ writes start.mem false) ||
        fresh.any (asmWritable μ writes after.mem true)

/-- The contents assembly may read, labelled by public handle for an event. -/
def asmReadHandles (effects : Effects Nat) (s : TraceState N w) : List (Nat × List WUnit) :=
  s.escaped.zipIdx.filterMap fun ((x, a), h) => do
    guard (asmMayAccess μ effects.reads x)
    let b ← (s.mem.mem x).blocks[a]?
    guard b.live
    return (h, b.units.map (s.worldUnit μ))

/-- The assembly plus the declared result types and its arguments, as the
world sees them through the accessible allocations of this execution. -/
def asmRequest (b : AsmBlock) (rs : List Ty) (args : List (DVal CoreDialect))
    (view : TraceState N w) : AsmRequest :=
  let observed := asmReadHandles μ b.decl.effects view
  ⟨b, rs, view.worldVal μ args, observed.map Prod.fst, observed.map Prod.snd⟩

/-- The contents of one allocation in a pure assembly key. The key uses
program allocation identities, so granting an unrelated external handle
cannot change the key of a repeated private pointer operand. -/
structure AsmRead (N : Type) where
  memory : N
  alloc : AllocId
  units : List WUnit
  deriving DecidableEq

/-- The identity that determines an unobservable answer. The matching rule
compares its finite set of read allocations independently of traversal order. -/
structure AsmKey (N : Type) where
  block : AsmBlock
  results : List Ty
  args : List (DVal CoreDialect)
  reads : List (AsmRead N)

def AsmKey.Agrees (k l : AsmKey N) : Prop :=
  k.block = l.block ∧ k.results = l.results ∧ k.args = l.args ∧ k.reads.Perm l.reads

/-- A pointer fragment in readable memory keeps its allocation identity
while live. Observing a dangling stored fragment produces poison. -/
def asmKeyUnit (s : TraceState N w) {u : Nat} : MemUnit u → WUnit
  | .bits b => .bits b.toNat
  | .poison => .poison
  | .frag n p i =>
    match Renaming.ptr μ s.mem (fun _ a => some a) n p with
    | some q => .frag n q.prov q.offset i
    | none => .poison

/-- The key keeps each actual typed operand. A defined dangling pointer
and a poison pointer have different result-poison obligations. Keeping a
dangling operand in the key does not grant access to its dead allocation. -/
def asmKey (b : AsmBlock) (rs : List Ty) (args : List (DVal CoreDialect))
    (view : TraceState N w) : AsmKey N :=
  let reads := view.escaped.filterMap fun (x, a) => do
    guard (asmMayAccess μ b.decl.effects.reads x)
    let block ← (view.mem.mem x).blocks[a]?
    guard block.live
    return (⟨x, a, block.units.map (asmKeyUnit μ view)⟩ : AsmRead N)
  ⟨b, rs, args, reads⟩

/-- A write needs permission for its destination. Both allocation and free
need allocation permission. The ordinary world action also checks liveness,
bounds, heap ownership, constness and the handles in pointer fragments. -/
def asmActionPermitted (effects : Effects Nat) (s : TraceState N w) : WorldAct → Bool
  | .alloc n .. => asmMayAccess μ effects.allocates (μ n)
  | .free h => (s.escaped[h]?).any fun p => asmMayAccess μ effects.allocates p.1
  | .store h .. => (s.escaped[h]?).any fun p => asmMayAccess μ effects.writes p.1

def applyAsmAction (effects : Effects Nat) (s : TraceState N w) (a : WorldAct) :
    Option (TraceState N w) :=
  if asmActionPermitted μ effects s a then a.apply μ s else none

def asmPoisoned : DVal CoreDialect → Bool
  | ⟨.int _, .poison⟩ | ⟨.float _ _, .poison⟩ | ⟨.ptr _, .poison⟩ => true
  | _ => false

/-- Read an answer against the same view that produced the request. New
world allocations keep their handles after temporary operand handles expire.
A poison operand propagates to every result. An instruction can make poison
from defined operands only if it declares that effect. -/
def finishAsm (b : AsmBlock) (rs : List Ty) (args : List (DVal CoreDialect))
    (s view after : TraceState N w) (reply : Reply) :
    Option (List (DVal CoreDialect) × TraceState N w) := do
  let values ← readReply μ after rs reply
  guard (if args.any asmPoisoned then values.all asmPoisoned else
    b.decl.effects.mayPoison || !values.any asmPoisoned)
  let fresh := after.escaped.drop view.escaped.length
  let persistent := s.escaped ++ fresh
  let escaped := if asmEscapes μ b.decl.effects s after fresh then
    after.escaped else persistent
  return (values, {after with escaped})

/-- The ordered world's ordinary reply, in external handle names. -/
def answerAsm (b : AsmBlock) (rs : List Ty) (args : List (DVal CoreDialect))
    (s view : TraceState N w) (answer : Reply × List WorldAct) :
    Option (List (DVal CoreDialect) × TraceState N w) := do
  let after ← answer.2.foldlM (applyAsmAction μ b.decl.effects) view
  finishAsm μ b rs args s view after answer.1

/-- A keyed reply uses stable references, including references to allocations
made earlier in this answer. Each action goes through the same permission
and validity checks as an action in an observable answer. -/
def answerPureAsm (b : AsmBlock) (rs : List Ty) (args : List (DVal CoreDialect))
    (s view : TraceState N w) (answer : AsmAnswer) :
    Option (List (DVal CoreDialect) × TraceState N w) := do
  let start := view.escaped.length
  let after ← answer.actions.foldlM (fun st a => do
    applyAsmAction μ b.decl.effects st (← a.resolve μ start st)) view
  let reply ← answer.values.mapM (AsmValue.resolve μ start after)
  finishAsm μ b rs args s view after reply

/-- The answer can give results and actions, or report program UB when the
instruction declares that possibility. An inadmissible answer is distinct
from an answer that reports UB. -/
inductive AsmResponse (α : Type) where
  | returned (value : α)
  | ub (reason : String)

/-- The answer recorded for an observable assembly event. -/
abbrev AsmTraceAnswer := AsmResponse (Reply × List WorldAct)

/-- The answers of a fixed world to unobservable assembly. Its answer cannot
depend on the point in the trace or the order in which memory was visited. -/
structure AsmOracle (N : Type) where
  answer : AsmKey N → Option (AsmResponse AsmAnswer)
  agrees : ∀ {k l}, k.Agrees l → answer k = answer l

/-- Observable assembly asks the next ordered question. Unobservable assembly
consults only its key and adds no act. Both paths check the same answer. -/
def traceAsm (oracle : AsmOracle N) (b : AsmBlock) (rs : List Ty)
    (args : List (DVal CoreDialect)) :
    TraceM (Act AsmRequest AsmTraceAnswer) (TraceState N w) (List (DVal CoreDialect)) :=
  fun s out =>
    let view := asmView μ b.decl.effects.reads s args
    if b.decl.effects.observable then
      let event := asmRequest μ b rs args view
      (∃ a vs after, answerAsm μ b rs args s view a = some (vs, after) ∧
        out = .ok (vs, [⟨event, .returned a⟩], after)) ∨
      (∃ r, b.decl.effects.mayUB = true ∧ out = .error (r, [⟨event, .ub r⟩]))
    else
      match oracle.answer (asmKey μ b rs args view) with
      | none => False
      | some (.ub r) => b.decl.effects.mayUB = true ∧ out = .error (r, [])
      | some (.returned a) => ∃ vs after,
        answerPureAsm μ b rs args s view a = some (vs, after) ∧ out = .ok (vs, [], after)

/-- Two executions of unobservable assembly from the same state and operands
at the same fixed oracle have the same complete outcome. In particular a
repeated scalar computation cannot choose a different answer. -/
theorem traceAsm_keyed_deterministic {oracle : AsmOracle N} {b : AsmBlock}
    {rs : List Ty} {args : List (DVal CoreDialect)} {s : TraceState N w} {a c}
    (ho : b.decl.effects.observable = false)
    (ha : traceAsm μ oracle b rs args s a) (hc : traceAsm μ oracle b rs args s c) : a = c := by
  let view := asmView μ b.decl.effects.reads s args
  simp only [traceAsm, ho, Bool.false_eq_true, ↓reduceIte] at ha hc
  change (match oracle.answer (asmKey μ b rs args view) with
    | none => False
    | some (.ub r) => b.decl.effects.mayUB = true ∧ a = .error (r, [])
    | some (.returned reply) => ∃ vs after,
      answerPureAsm μ b rs args s view reply = some (vs, after) ∧ a = .ok (vs, [], after)) at ha
  change (match oracle.answer (asmKey μ b rs args view) with
    | none => False
    | some (.ub r) => b.decl.effects.mayUB = true ∧ c = .error (r, [])
    | some (.returned reply) => ∃ vs after,
      answerPureAsm μ b rs args s view reply = some (vs, after) ∧ c = .ok (vs, [], after)) at hc
  cases h : oracle.answer (asmKey μ b rs args view) with
  | none => rw [h] at ha; exact ha.elim
  | some response =>
    rw [h] at ha hc
    cases response with
    | ub => exact ha.2.trans hc.2.symm
    | returned reply =>
      obtain ⟨av, s₁, h₁, rfl⟩ := ha
      obtain ⟨cv, s₂, h₂, rfl⟩ := hc
      rw [h₁] at h₂
      cases h₂
      rfl

end Koan.Core
