import Koan.Core.Signature
import Koan.Core.TailCallRule
import Koan.Validation.Layout
import Koan.Validation.Scope

/-!
The core dialect's part of validation: which core types are valid, which
symbols core ops refer to, the rules of `ret`, `call` and `tailCall`, which
read the op's context, the width rules of `zext`, `sext` and `trunc`
(ADR-2026-10-29-2006), the format rules of `fpext` and `fptrunc` (the
human's ruling of 2026-11-12 on pmatos/funk#354), the rule that no float op
carries a reserved word, `contract` or `reassoc` (ADR-2026-11-09-1549),
the rule that a float op that rounds rounds with the mode `rne`
(ADR-2026-11-11-1801), the rules of `alloca` (ADR-2026-11-14-0915), the
rules of the loads and stores (ADR-2026-11-14-2316), the rule of a copy
or a move, `memCopy`, and of a fill, `memSet` (ADR-2026-11-18-2131), the
width that a fill asks of its memory's units, the width and the integral
memory that `ptrExpose` and `ptrFromInt` ask of their memory's pointers
(pmatos/funk#232), the rule of `fieldAddr`,
which reads the layouts of the op's table (pmatos/funk#236), the rule of
`globalAddr`, which reads the globals of the op's table (#49), the
memory of `funcAddr` (#48), the rule of `asmBlock`, whose target is the
one its enclosing table declares, and the memories its effects name, which
the module's data layout checks (#52), the
units and alignment of a field of an aggregate's layout
(ADR-2026-11-16-1546), and the extension markers that a parameter or a
result may carry (ADR-2026-11-09-1547).
An indirect call names its parameter and result types at the site. Its
leading operand is a pointer in memory zero. Target lookup, which may
select a definition or an external declaration, and the check against its
signature occur when the call executes. A direct tail call names a function
of the module, never an external declaration, that takes its operands and
gives its caller's results. An indirect tail call has no rule here: it
checks its target's types and result markers when it executes (#54, #248).
The general rules of the previous sections already
check every op's operand and result types against its signature, so these
are all the rules of the core dialect. It has no rule over a whole function.
-/

namespace Koan.Core

/--
A core type is valid when it is `iN` with `1 ≤ N ≤ maxWidth`, or
`float<e,m>` with `e ≥ 2`, `m ≥ 1` and `1 + e + m ≤ maxWidth`. `i0` is not a
type. A float format needs at least 2 exponent bits and 1 mantissa bit, the
smallest that Lean's float model accepts, and is no wider than the widest
integer type (ADR-2026-11-09-1549). A pointer type `ptr<N>` is valid when
`N` is a memory number, at most `2^24 - 1`. Whether the module has memory
`N` is the rule of the module's data layout, which reads the memory that
the type names: every module has the default memory, so `ptr`, which is
`ptr<0>`, is always in it, and `ptr<N>` with `N ≥ 1` is when the layout
declares memory `N` (ADR-2026-11-12-1821).
-/
def Ty.Valid : Ty → Prop
  | .int w => 1 ≤ w ∧ w ≤ maxWidth
  | .float e m => 2 ≤ e ∧ 1 ≤ m ∧ floatWidth e m ≤ maxWidth
  | .ptr n => n ≤ maxMemory

instance : DecidablePred Ty.Valid := fun t => by
  cases t <;> unfold Ty.Valid <;> infer_instance

/-- The memory that a core type points into: `N` for `ptr<N>`, and none for
an integer or a float. -/
def Ty.memory : Ty → Option Nat
  | .ptr n => some n
  | _ => none

/-- The least power of two that is at least `n`, `Nat.nextPowerOfTwo`
written as a loop of at most `n` doublings, by structural recursion, so that
the rules of validation that use it rest on no axiom. -/
def pow2AtLeast (n : Nat) : Nat := go n 1
where
  /-- Doubles `p` while it is below `n`, at most `k` times. -/
  go : Nat → Nat → Nat
    | 0, p => p
    | k + 1, p => if p < n then go k (p * 2) else p

theorem pow2AtLeast.two_mul_le {p q : Nat} (hp : p.isPowerOfTwo) (hq : q.isPowerOfTwo)
    (h : p < q) : p * 2 ≤ q := by
  obtain ⟨a, rfl⟩ := hp
  obtain ⟨b, rfl⟩ := hq
  have hab : a < b := (Nat.pow_lt_pow_iff_right (by decide)).mp h
  rw [← Nat.pow_succ]
  exact Nat.pow_le_pow_right (by decide) hab

theorem pow2AtLeast.go_spec (n : Nat) : ∀ (k p : Nat), p.isPowerOfTwo →
    (∀ q, n ≤ q → q.isPowerOfTwo → p ≤ q) → n - p ≤ k →
      n ≤ pow2AtLeast.go n k p ∧ (pow2AtLeast.go n k p).isPowerOfTwo ∧
        ∀ q, n ≤ q → q.isPowerOfTwo → pow2AtLeast.go n k p ≤ q
  | 0, p, hp, hm, h => by
    rw [pow2AtLeast.go]
    exact ⟨by omega, hp, hm⟩
  | k + 1, p, hp, hm, h => by
    rw [pow2AtLeast.go]
    split
    · rename_i hlt
      have hpos := Nat.pos_of_isPowerOfTwo hp
      exact pow2AtLeast.go_spec n k (p * 2) (Nat.isPowerOfTwo_mul_two_of_isPowerOfTwo hp)
        (fun q hq hq2 => pow2AtLeast.two_mul_le hp hq2 (by omega)) (by omega)
    · exact ⟨by omega, hp, hm⟩

/-- The loop is `Nat.nextPowerOfTwo`. -/
theorem pow2AtLeast_eq (n : Nat) : pow2AtLeast n = n.nextPowerOfTwo := by
  have h := pow2AtLeast.go_spec n n 1 Nat.isPowerOfTwo_one
    (fun q _ hq => Nat.pos_of_isPowerOfTwo hq) (by omega)
  exact (Nat.nextPowerOfTwo_eq_iff.mpr h).symm

/-- The units that a field of the type takes in the memory `n` of a module
whose memories have the entries `lay`, and its alignment there, in units
(ADR-2026-11-16-1546): an integer, a float or a pointer takes the units of
its bits, as `alloca` counts them, a float those of its `1 + e + m` bits,
aligned to the least power of two that is at least those units, but a
pointer of the memory `n` itself to the alignment that its entry gives its
pointers. Every core type may be a field: floats are, now that pmatos/funk#264 gives
them their units (pmatos/funk#236). -/
def Ty.fieldShape (lay : Nat → MemLayout) (n : Nat) : Ty → Option (Nat × Nat)
  | .int w => some ((lay n).bitsUnits w, pow2AtLeast ((lay n).bitsUnits w))
  | .ptr m =>
    let u := (lay n).bitsUnits (lay m).pointer
    some (u, if m = n then (lay n).align.getD (pow2AtLeast u) else pow2AtLeast u)
  | .float fe fm =>
    some ((lay n).bitsUnits (floatWidth fe fm), pow2AtLeast ((lay n).bitsUnits (floatWidth fe fm)))

/-- The type that `alloca` allocates values of, which it carries in its
attributes, so that the data layout checks the memory a pointer type there
names. A type that is not valid, such as a pointer of a memory above the
bound, breaks `alloca`'s own rule and names no memory to check, as a type
written for a value cannot be out of bounds. An assembly block carries
the memories its effects name explicitly, each checked as the memory of a
pointer type, even when no operand points into it (ADR-2026-11-09-1552).
No other core op carries a type of its own: `call`'s are its callee's, and
`ret`'s the function's results. -/
def Op.attrTypes : Op → List Ty
  | .asmBlock b _ _ => b.decl.memories.map Ty.ptr
  | .alloca _ t _ _ _ => if t.Valid then [t] else []
  | _ => []

/-- A layout, as the rule of an op sees it, admits the field `i` in the
memory `n`, with an index of an element when `indexed`: the layout is of
memory `n`, it has a field `i`, and that field is repeated when an index
names one of its elements. -/
def _root_.Koan.LayoutRef.admits (l : LayoutRef) (i n : Nat) (indexed : Bool) : Bool :=
  l.mem == n && match l.counts[i]? with
    | some c => !indexed || c.isSome
    | none => false

/-- The memories whose units an op writes values of, each with the width of
those values: a fill, `memSet`, writes values of `iV` in the units of its
memory, so it asks that they be `V` bits wide (the human's ruling on
pmatos/funk#251: a fill writes one unit value, sized to the memory's unit). The
module's data layout checks it, as it checks the memories that types
name. No other core op asks a width of a unit. -/
def Op.unitWidths : Op → List (Nat × Nat)
  | .memSet _ v _ n => [(n, v)]
  | _ => []

/-- The memories whose pointers an op turns into integers or back, each
with the width of the integer: `ptrExpose` and `ptrFromInt` ask that it be
the width of their memory's pointers (the human's ruling of 2026-11-18 on
pmatos/funk#232, Q2), and that the memory be integral (the human's ruling of
2026-11-11 on pmatos/funk#231). The module's data layout checks both. No other core
op turns a pointer into an integer. -/
def Op.addrWidths : Op → List (Nat × Nat)
  | .ptrExpose n w | .ptrFromInt n w => [(n, w)]
  | _ => []

/-- `call` and `tail_call` refer to their callee's symbol, and `funcAddr` to the symbol
whose address it gives, both in the callee role: each names a definition
or an external declaration of the op's table. No other core op refers to
a function. `fieldAddr` names a layout and `globalAddr` a global, which
their own rules check. -/
def Op.symbolRefs : Op → List FuncRef
  | .call f _ _ | .tailCall f _ => [⟨f, true⟩]
  | .funcAddr f _ => [⟨f, true⟩]
  | _ => []

/-- The rounding mode of a float op of two operands: the mode of `fadd`,
`fsub`, `fmul` and `fdiv`, and none for `frem` and `fmod`, which do not
round. -/
def FBin.mode : FBin → Option RoundingMode
  | .fadd r | .fsub r | .fmul r | .fdiv r => some r
  | .frem | .fmod => none

/-- The rounding mode of a float op of one operand: the mode of `sqrt`,
and none for `fneg` and `fabs`, which do not round. -/
def FUnary.mode : FUnary → Option RoundingMode
  | .sqrt r => some r
  | .fneg | .fabs => none

/--
The core rules of an op beyond its signature.

* `ret` returns values of the function's result types, any number of them.
* A direct call requires the fixed input types of its definition or declaration
  and the exact result types. A variadic declaration accepts additional operands.
* `tail_call @g` names a function of the module, never a declaration (the
  human's ruling of 2026-12-05 on #54, Q3 A), whose parameter types are its
  operand types and whose result types are the caller's
  (ADR-2026-11-09-1553). An indirect tail call has no rule: its pick admits
  only such a function that also marks each result the caller marks, and
  any other target is UB (the human's ruling of 2026-12-09 on #248).
* `zext` and `sext` strictly widen, from `iM` to `iN` with `M < N`, and
  `trunc` strictly narrows, with `N < M`. A width change to the same width
  is not an op: the value itself is.
* `fpext` converts from `float<e,m>` to a format that holds every value of
  it, `float<e',m'>` with `e ≤ e'` and `m ≤ m'`, other than itself, so it
  never rounds. `fptrunc` converts to a format that cannot hold every
  value of the source, with `e' < e` or `m' < m`, and rounds. So every
  ordered pair of two formats takes exactly one of the two: `f32` to `f64`
  takes `fpext`, `f64` to `f32` takes `fptrunc`, and so do `bf16` to `f16`
  and `f16` to `bf16`, since `f16` has fewer exponent bits than `bf16` and
  more mantissa bits. A conversion to the same format is not an op.
* A float op carries neither `contract` nor `reassoc`. They are reserved
  words, permissions for passes that M2's optimizer decides, not meanings
  of an op (ADR-2026-11-09-1549).
* A float op that rounds, `fadd`, `fsub`, `fmul`, `fdiv`, `sqrt`, `fma`,
  `sitofp`, `uitofp` and `fptrunc`, rounds with the mode `rne`, round to
  nearest even, the one M1 accepts: the other modes are hooks in the
  format for a later milestone (ADR-2026-11-11-1801; the human's ruling
  of 2026-11-15 on pmatos/funk#229).
* `alloca` allocates on the stack, the one kind M1 accepts: `global` and
  `heap` are hooks in the format, which a later milestone may accept
  (ADR-2026-11-09-1542). It allocates at least one value, aligned to a
  power of two of units (the human's ruling of 2026-11-11 on pmatos/funk#231) no
  larger than `MemLayout.limit`, the data layout's rule for its own
  alignments (`MemLayout.ValidAlign`; the human's ruling of 2026-11-14 on
  pmatos/funk#382), and its type is a valid type: an integer, a pointer, as stage
  4d-2b of pmatos/funk#231 adds pointer loads and stores (the human's ruling of
  2026-11-14 on pmatos/funk#382), or a float, as pmatos/funk#264 adds float loads and stores
  (the human's ruling of 2026-11-15 on pmatos/funk#397). Its count has no bound: an allocation larger than a
  machine holds is a resource error at run time,
  as a deep recursion is, and not a rule of validation. Its result names
  its memory, and a pointer type that it allocates values of names one
  too (`Op.attrTypes`), so the module's data layout checks that the module
  has each (ADR-2026-11-14-0915).
* `load` has the ordering `nonatomic`, the one M1 accepts: the other
  orderings are hooks in the format for a concurrency model
  (ADR-2026-11-09-1542). An alignment that it writes is a power of two no
  larger than `MemLayout.limit` (`MemLayout.ValidAlign`), as `alloca`'s
  is; one that it does not write is the natural alignment of its type in
  its memory. Its result is an integer type and its operand a pointer, and
  validation checks both types as it checks every type: the width is valid
  and the module has the memory.
* `store` has the rules of `load`: the ordering `nonatomic`, and an
  alignment that it writes valid as `alloca`'s is. Its operands are an
  integer type, the value it stores, and a pointer, which validation
  checks as it checks every type.
* `loadPtr` and `storePtr`, the loads and stores of a pointer, have the
  rules of `load`. The pointer they load or store is a value of the
  function, so validation checks that the module has its memory as it
  checks every type.
* `loadFloat` and `storeFloat`, the loads and stores of a float, have the
  rules of `load`. The float type they load or store is checked as every
  type is: a valid format.
* `fieldAddr s i n w` names a layout of an aggregate of its own table, `s`,
  whose memory is `n`, the memory of its pointer; `i` is one of that
  layout's fields, counted from 0; and it takes an index only for a
  repeated field (pmatos/funk#236). A field that is repeated may be named with no
  index, which gives its first element. The index's value is not checked:
  an element out of the field's range is an address, as for `ptradd`
  (the human's ruling of 2026-11-16 on pmatos/funk#236, Q3 A).
* `globalAddr s n` names a global of its own table, `s`, whose memory is
  `n`, the memory of its result (#49). An op names only the items of its
  own table, as `call` does, so a function of a nested module names the
  globals of that module, and a function of its parent does not
  (ADR-2026-11-10-1510).
* `funcAddr s n` gives a pointer of memory 0, `n = 0`: a function's
  allocation is in memory 0 (the human's ruling of 2026-11-19 on #48,
  Q1). Its symbol names a definition in its own table. External declarations
  supply direct callees only.
* `memCopy`, a copy or a move, has the ordering `nonatomic`. Its two
  pointers and its length are values of the function, so validation checks
  that the module has their memory, and that the length's width is valid,
  as it checks every type. Its text already asks that the two pointers be
  of one memory.
* `memSet`, a fill, has the ordering `nonatomic`. Its pointer, value and
  length are values of the function, which validation checks as it checks
  every type, and the module's data layout checks that the value is as
  wide as a unit of the pointer's memory (`Op.unitWidths`).
* `ptrExpose` and `ptrFromInt` have no rule beyond their signatures. The
  module's data layout checks that the integer is as wide as the pointers
  of the pointer's memory, and that the memory is not non-integral
  (`Op.addrWidths`): no pointer of a non-integral memory becomes an
  integer, as in LLVM.
* `asmBlock` names the target that its enclosing table declares. A table
  without a target, or with another one, rejects it (the human's ruling of
  2026-12-03 on #52, ADR-2026-11-09-1552).

Every other op has no rule beyond its signature.
-/
def Op.Valid (ctx : OpContext CoreDialect) : Op → Prop
  | .ret ts => ts = ctx.results
  | .asmBlock b _ _ => ctx.target = some b.target
  | .call f ts rs => ctx.symbols f = some ⟨ts, rs⟩ ∨
      ctx.declarations f (acceptsCall (d := CoreDialect) ts rs) = true
  | .tailCall f ts => ctx.symbols f = some ⟨ts, ctx.results⟩
  | .zext m n | .sext m n => m < n
  | .trunc m n => n < m
  | .fpext e m e' m' => e ≤ e' ∧ m ≤ m' ∧ ¬(e = e' ∧ m = m')
  | .fptrunc r e m e' m' => r = .rne ∧ ¬(e ≤ e' ∧ m ≤ m')
  | .sitofp r .. | .uitofp r .. => r = .rne
  | .fcmp _ fl .. => fl.Reserved = false
  | .fbin o fl .. => fl.Reserved = false ∧ ∀ r ∈ o.mode, r = .rne
  | .funary o fl .. => fl.Reserved = false ∧ ∀ r ∈ o.mode, r = .rne
  | .fma fl r .. => fl.Reserved = false ∧ r = .rne
  | .alloca k t c a _ => k = .stack ∧ 1 ≤ c ∧ (∀ x ∈ a, MemLayout.ValidAlign x) ∧
      t.Valid
  | .load o _ a _ | .store o _ a _ | .loadPtr o _ a _ | .storePtr o _ a _
  | .loadFloat o _ _ a _ | .storeFloat o _ _ a _
  | .volatileLoad o _ a _ | .volatileStore o _ a _ =>
    o = .nonatomic ∧ ∀ x ∈ a, MemLayout.ValidAlign x
  | .memCopy _ o _ _ | .memSet o _ _ _ => o = .nonatomic
  | .fieldAddr s i n w => (ctx.layouts s).map (·.admits i n w.isSome) = some true
  | .globalAddr s n => ctx.globals s = some n
  | .funcAddr _ n => n = 0
  | _ => True

/--
Whether a parameter or a result of a core type may carry the attributes
`as` after its type: none, or one extension marker, `sext` or `zext`, on an
integer narrower than 32 bits (ADR-2026-11-09-1547). A marked parameter is
extended by the caller and a marked result by the callee, to 32 bits, by
its sign with `sext` and with zeros with `zext`.
-/
def Ty.sigAttrsAllowed : Ty → List Attr → Bool
  | _, [] => true
  | .int w, [.word m] => decide (w < 32) && (m == "sext" || m == "zext")
  | _, _ => false

end Koan.Core

namespace Koan

instance : DialectValidation CoreDialect where
  validTy := Core.Ty.Valid
  symbolRefs := Core.Op.symbolRefs
  validOp := Core.Op.Valid
  validFunc := Core.Func.TailValid
  tyMemory := Core.Ty.memory
  opTypes := Core.Op.attrTypes
  opUnits := Core.Op.unitWidths
  opAddrs := Core.Op.addrWidths
  fieldShape := Core.Ty.fieldShape
  validSigAttrs _ _ t as := Core.Ty.sigAttrsAllowed t as = true

end Koan
