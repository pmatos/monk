import Koan.Core.CallMarkers
import Koan.Core.Signature
import Koan.Syntax.FuncAttrs
import Koan.Validation.Scope
import Koan.Validation.Search

/-!
The rules of a proper tail call beyond the callee's signature (#54,
ADR-2026-11-09-1553), as the human ruled them on 2026-12-05:

* no pointer derived from one of the function's own stack allocations
  escapes (Q1 A), through `ptradd`, `fieldAddr` or a block argument to a
  call or tail call, a pointer stored, `ptr_expose`, `asm`, or an op of
  another dialect;
* System V AMD64 on x86-64 classifies the caller's incoming arguments and
  the callee's, and the callee's stack bytes, padded to 16, are at most the
  caller's (Q2 A). The hidden result-area pointer counts first, as for a
  call;
* a direct tail call's callee marks each result that the caller marks, with
  the same `sext` or `zext` (Q2 A), and returns an aggregate through `sret`
  exactly where the caller does, of the same layout (#53): under the
  human's ruling of 2026-12-09 on #260, option (b), the chain's first call
  copies the last callee's result into the memory it made. The indirect form states no markers:
  its pick admits only a function whose markers agree with the caller's,
  and any other pick is UB (`Module.tailCallable`, the human's ruling of
  2026-12-09 on #248). It checks the stack bytes of the
  parameter types that it states, which the picked function must take.

The rules are functions that return `Bool`, and `Func.TailValid` says that
they return `true`. They read the function through a dialect view, so their
escape test sees the operands of another dialect's ops too.
-/

namespace Koan

namespace Core

/-- The least multiple of 16 that is at least `n`. -/
def align16 (n : Nat) : Nat := (n + 15) / 16 * 16

/-- The eightbytes that a value of a core type takes. -/
def Ty.words : Ty → Nat
  | .int w => max 1 ((w + 63) / 64)
  | .float e m => max 1 ((floatWidth e m + 63) / 64)
  | .ptr _ => 1

/-- The registers and stack bytes taken by the arguments placed so far. -/
structure Place where
  /-- The general-purpose registers in use. -/
  gp : Nat
  /-- The SSE registers in use. -/
  xmm : Nat
  /-- The stack bytes taken. -/
  stack : Nat
  deriving Repr, DecidableEq

/--
Places one argument after those placed so far, by System V AMD64
(`src/monk_x86_64/abi/layout.mojo`): one INTEGER eightbyte takes a
general-purpose register, or the next stack eightbyte; two INTEGER
eightbytes take two registers when both are free, and otherwise 16 bytes at
a multiple of 16; an SSE eightbyte takes an SSE register, or the next stack
eightbyte; 16 bytes of SSE, as `__float128`, take one SSE register, and
otherwise 16 bytes at a multiple of 16; a value that passes in memory takes
`Ty.words` eightbytes on the stack. A register left free goes to a later
argument.
-/
def Place.next (p : Place) : Ty → Place
  | .int w =>
    if w ≤ 64 then
      if p.gp < 6 then { p with gp := p.gp + 1 } else { p with stack := p.stack + 8 }
    else if w ≤ 128 then
      if p.gp + 2 ≤ 6 then { p with gp := p.gp + 2 }
      else { p with stack := align16 p.stack + 16 }
    else { p with stack := p.stack + 8 * Ty.words (.int w) }
  | .ptr _ =>
    if p.gp < 6 then { p with gp := p.gp + 1 } else { p with stack := p.stack + 8 }
  | .float e m =>
    if floatWidth e m ≤ 64 then
      if p.xmm < 8 then { p with xmm := p.xmm + 1 } else { p with stack := p.stack + 8 }
    else if floatWidth e m ≤ 128 then
      if p.xmm < 8 then { p with xmm := p.xmm + 1 }
      else { p with stack := align16 p.stack + 16 }
    else { p with stack := p.stack + 8 * Ty.words (.float e m) }

/-- The registers in use before the first argument: the hidden result-area
pointer takes the first general-purpose register when the results go in
memory. -/
def Place.ofHidden (hidden : Bool) : Place :=
  if hidden then ⟨1, 0, 0⟩ else ⟨0, 0, 0⟩

/-- The stack bytes that the arguments `ts` take, padded to 16, with the
hidden result-area pointer first when `hidden`. -/
def stackBytes (hidden : Bool) (ts : List Ty) : Nat :=
  align16 (ts.foldl Place.next (Place.ofHidden hidden)).stack

/-- Whether the results go in a result area: more than two eightbytes, the
rule of `src/monk_x86_64/abi/results.mojo`. -/
def resultsInMemory (rs : List Ty) : Bool :=
  2 < (rs.map Ty.words).sum

/-- The marker of each result. -/
def markers (as : List (List Attr)) : List (Option Bool) := as.map marker?

/-- The core type that a host type is, when the view gives one. -/
def hostType (v : DialectView CoreDialect host) (t : host.Ty) : Option Ty := v.ty t

/-- The eightbytes that a host type takes; a type that the core view does
not name counts as 16 bytes on the stack, so the rule stays total and
refuses what it cannot classify. -/
def hostWords (v : DialectView CoreDialect host) (t : host.Ty) : Nat :=
  match hostType v t with
  | some t => t.words
  | none => 2

/-- Whether the function's results go in a result area. -/
def hostResultsInMemory (v : DialectView CoreDialect host) (f : Func host) : Bool :=
  2 < (f.results.map (hostWords v)).sum

/-- The bytes of the caller's incoming stack-argument area, as its own
caller laid them out: its parameters, preceded by the hidden result-area
pointer when its results go in memory. -/
def hostStackOf (v : DialectView CoreDialect host) (f : Func host) : Nat :=
  let hidden := hostResultsInMemory v f
  align16 (f.params.foldl (fun p x =>
    match hostType v x.2 with
    | some t => p.next t
    | none => { p with stack := p.stack + 16 }) (Place.ofHidden hidden)).stack

/-- Whether the callee's stack arguments, padded to 16, fit in the caller's
incoming stack-argument area. -/
def stackFits (v : DialectView CoreDialect host) (f : Func host) (ts : List Ty) : Bool :=
  let hidden := hostResultsInMemory v f
  decide (stackBytes hidden ts ≤ hostStackOf v f)

/-- The layout that each result comes back in through `sret`, if any. -/
def sretLayouts (as : List (List Attr)) : List (Option Name) := as.map sretLayout?

/-- Whether the callee `s` marks each result that the caller marks with the
same extension marker, and returns an aggregate through `sret` exactly where
the caller does, of the same layout: the chain's first call makes the
memory of the result and copies into it, so the callee's result must come
back as the caller's does (the human's ruling of 2026-12-09 on #260,
option (b)). A context that does not give the callee's attributes gives no
marker, and the rule then holds: a module's check gives them for every
function. -/
def calleeMarkersOk (ctx : FuncContext host) (f : Func host) (s : Name) : Bool :=
  match ctx.resultAttrs s with
  | none => true
  | some as =>
    markersAgree (markers f.resultAttrsAll) (markers (padAttrs f.results.length as)) &&
      sretLayouts f.resultAttrsAll == sretLayouts (padAttrs f.results.length as)

/-!
# Values derived from an allocation
-/

/-- The ops of the blocks that the function rule reads, in order. -/
def blockOps (bs : List (Block host)) : List (Operation host) := bs.flatMap (·.body)

/-- Every value that the function defines: its parameters, then the
arguments and op results of its blocks, in order. -/
def allDefs (f : Func host) (bs : List (Block host)) : List (Name × host.Ty) :=
  f.params ++ bs.flatMap Block.defs

/-- The pair of a `ptradd` or a `fieldAddr` from its pointer operand to its
result, when the op is one. -/
def ptrEdge (v : DialectView CoreDialect host) (o : Operation host) : List (Name × Name) :=
  match v.op o.op with
  | some (.ptradd ..) | some (.fieldAddr ..) =>
    match o.operands, o.results with
    | p :: _, r :: _ => [(p, r.1)]
    | _, _ => []
  | _ => []

/-- The pairs from the arguments a successor passes to the arguments of its
target block, for a block that `bs` holds. A label that names no block
passes nothing. -/
def succEdges (bs : List (Block host)) (o : Operation host) : List (Name × Name) :=
  o.succs.flatMap fun s =>
    match bs.find? (fun b => b.label == s.label) with
    | some b => s.args.zip (b.params.map (·.1))
    | none => []

/-- Every pair of a value and a value derived from it. -/
def derivEdges (v : DialectView CoreDialect host) (bs : List (Block host)) : List (Name × Name) :=
  (blockOps bs).flatMap fun o => ptrEdge v o ++ succEdges bs o

/-- The results of the function's stack allocations. -/
def allocaRoots (v : DialectView CoreDialect host) (bs : List (Block host)) : List Name :=
  (blockOps bs).filterMap fun o =>
    match v.op o.op, o.results.head? with
    | some (.alloca ..), some r => some r.1
    | _, _ => none

/-- One round of derivation: every name derived from a name already in
`d`, beside that list. -/
def deriveStep (es : List (Name × Name)) (d : List Name) : List Name :=
  d ++ es.filterMap fun e => if d.contains e.1 then some e.2 else none

/-- `n` rounds of derivation from `d`. -/
def deriveSteps (es : List (Name × Name)) : Nat → List Name → List Name
  | 0, d => d
  | n + 1, d => deriveSteps es n (deriveStep es d)

/-- The values derived from an allocation of the function: those that a
path in `derivEdges` reaches from `allocaRoots`, in at most as many rounds
as the function has definitions, which covers every path without a repeat. -/
def derivedNames (v : DialectView CoreDialect host) (f : Func host)
    (bs : List (Block host)) : List Name :=
  deriveSteps (derivEdges v bs) ((allDefs f bs).length + 1) (allocaRoots v bs)

/-- The values that an op passes out of the function, which are its
escapes: an operand of a call or a tail call, the value that a pointer
store writes, the operand of `ptr_expose`, an operand of `asm`, and an
operand of another dialect's op. A pointer that a load, a copy, a fill or
a store's address reads stays in the function. -/
def escapeOperands (v : DialectView CoreDialect host) (o : Operation host) : List Name :=
  match v.op o.op with
  | none => o.operands
  | some op =>
    match op with
    | .call .. | .callIndirect .. | .tailCall .. | .tailCallIndirect ..
    | .asmBlock .. => o.operands
    | .ptrExpose .. | .store .. | .storePtr .. | .volatileStore .. => o.operands.take 1
    | _ => []

/-- Whether a derived value escapes. -/
def escapes (v : DialectView CoreDialect host) (f : Func host)
    (bs : List (Block host)) : Bool :=
  let d := derivedNames v f bs
  (blockOps bs).any fun o => (escapeOperands v o).any fun x => d.contains x

/-- Whether the function has a tail call, direct or indirect. -/
def hasTailCall (v : DialectView CoreDialect host) (bs : List (Block host)) : Bool :=
  (blockOps bs).any fun o =>
    match v.op o.op with
    | some (.tailCall ..) | some (.tailCallIndirect ..) => true
    | _ => false

/-- The rules of one op of the function: a direct tail call's stack bytes
fit and its callee marks its results as the caller does; an indirect tail
call's stated parameter types fit. Every other op obeys them. -/
def tailOpOk (v : DialectView CoreDialect host) (ctx : FuncContext host) (f : Func host)
    (o : Operation host) : Bool :=
  match v.op o.op with
  | some (.tailCall s ts) => stackFits v f ts && calleeMarkersOk ctx f s
  | some (.tailCallIndirect ts) => stackFits v f ts
  | _ => true

/-- The core's rule of a function: when it has a tail call, no value
derived from one of its allocations escapes, and each tail call obeys its
rule. -/
def funcOk (v : DialectView CoreDialect host) (ctx : FuncContext host) (f : Func host) : Bool :=
  (if hasTailCall v ctx.blocks then !escapes v f ctx.blocks else true) &&
    (blockOps ctx.blocks).all (tailOpOk v ctx f)

/-- The core dialect's rule over a whole function, for what no op sees
alone: the tail-call rules that read the function's own allocations, its
signature and its callee's. The rule reads the function's blocks from the
context, which the check fills with `f.allBlocks`, so that the dialect's
value holds no walk over a recursive syntax. -/
def Func.TailValid (v : DialectView CoreDialect host) (ctx : FuncContext host) (f : Func host) : Prop :=
  funcOk v ctx f = true

instance (v : DialectView CoreDialect host) (ctx : FuncContext host) (f : Func host) :
    Decidable (Func.TailValid v ctx f) :=
  decidable_of_iff (funcOk v ctx f = true) Iff.rfl

/-- A valid function's stack-derived pointer does not escape when it has a
tail call. -/
theorem Func.TailValid.escape_free {v : DialectView CoreDialect host} {ctx : FuncContext host}
    {f : Func host} (h : Func.TailValid v ctx f) (hh : hasTailCall v ctx.blocks = true) :
    escapes v f ctx.blocks = false := by
  unfold Func.TailValid funcOk at h
  rw [Bool.and_eq_true, hh] at h
  simpa using h.1

/-- Each op of a valid function obeys its tail-call rule. -/
theorem Func.TailValid.ops {v : DialectView CoreDialect host} {ctx : FuncContext host}
    {f : Func host} (h : Func.TailValid v ctx f) :
    ∀ o ∈ blockOps ctx.blocks, tailOpOk v ctx f o = true := by
  unfold Func.TailValid funcOk at h
  rw [Bool.and_eq_true] at h
  exact List.all_eq_true.mp h.2

/-- The rule holds when no derived pointer escapes in a function with a
tail call and each op obeys its rule. -/
theorem Func.tailValid_of {v : DialectView CoreDialect host} {ctx : FuncContext host}
    {f : Func host} (he : hasTailCall v ctx.blocks = true → escapes v f ctx.blocks = false)
    (ho : ∀ o ∈ blockOps ctx.blocks, tailOpOk v ctx f o = true) : Func.TailValid v ctx f := by
  unfold Func.TailValid funcOk
  rw [Bool.and_eq_true, List.all_eq_true]
  refine ⟨?_, ho⟩
  by_cases hh : hasTailCall v ctx.blocks = true
  · rw [hh, he hh]; rfl
  · simp [hh]

end Core

end Koan
