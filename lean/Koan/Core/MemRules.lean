import Koan.Core.AsmPrimitive
import Koan.Core.RuleMaps
import Koan.Core.FloatArithLaws
import Koan.Core.FloatOfIntLaws
import Koan.Core.FloatConvertLaws
import Koan.Core.Alloca
import Koan.Core.FloatAccess
import Koan.Core.MemCopy
import Koan.Core.CallCopyMaps
import Koan.Core.MemSet
import Koan.Core.PtrInt
import Koan.Core.FieldAddr
import Koan.Core.GlobalAddr
import Koan.Core.FuncAddr
import Koan.Core.Lawful
import Koan.Execution.MemoryRuns

/-!
# The core's rules with memory

The core's semantics in one monad maps to its semantics in another, op by
op (`Koan.Core.RuleMaps`).

With memory, the core's rules are written for a monad that also has the
memory effect, over the memories of a run, whose layout entries are `lay`,
where the run names the core's memory `x` as `ρ x`. An op that touches
memory reads the entry `lay (ρ x)` of the memory it accesses
(ADR-2026-11-13-0906). `alloca`'s rule allocates in the memory of its
result, `load`'s, `loadPtr`'s and `loadFloat`'s read the memory of their
pointer, `store`'s, `storePtr`'s and `storeFloat`'s write it,
`memCopy`'s reads and writes the memory of its two pointers,
`memSet`'s writes the memory of its pointer, and `ptrExpose`'s and
`ptrFromInt`'s read the addresses of the memory of their pointer and
allocate there, under the address policy and resolver that the run gives
each op: each is its
rule with memory alone, and has no rule in the set monad. The run also
gives each op the items of its module that ops read (the section on the
items a run gives each op): `fieldAddr`, `globalAddr` and `funcAddr`
touch no memory, but the rule of `fieldAddr` reads the layout it names
there, that of `globalAddr` where the global it names starts, and that of
`funcAddr` where the function it names starts, so each too has a rule
with memory alone.
Every other core op touches no memory and reads no item, and its rule with
memory is its rule. The core's semantics with memory runs those rules in the state layer
over the set monad, op by op; an op with no rule, as `call`, has no outcome
there, as in the set monad.

Lifting a computation of the set monad into the state layer keeps choice
and UB, so it maps each rule in the set monad to the same rule with memory.
So each core op but `alloca`, the loads and stores, `fieldAddr`,
`globalAddr`, `funcAddr`, `memCopy`, `memSet`, `ptrExpose`,
`ptrFromInt`, `asmBlock` and the indirect calls, tail or not, whose picks
read the functions' addresses among the run's items, is tied: it runs with memory by its rule in the set monad
and keeps the memories. Each obligation with memory of a tied op follows from
its own tie and its obligation in the set monad, and the untied ops but
`asmBlock` meet each by their own proofs (the sections on the stack
allocation, load, store, pointer load, pointer store, float load, float
store, field address, global address, copy and move, fill, and pointers
as integers obligations). `asmBlock` runs by `Koan.Core.AsmPrimitive`.
The exit of every core op is tied, an indirect tail call's included.
No theorem asks that the whole core dialect lift the set monad.
-/

namespace Koan.Core

/-! # The rules with memory -/

section

variable {N : Type} {m : Type → Type} [Monad m] [MonadChoice m] [MonadUB m]

/-- The rule of each core op that is not a terminator, with memory: in any
monad with choice, UB and the memory effect on the memories of a run whose
layout entries are `lay`, where the run names the core's memory `x` as
`ρ x` and gives each op the items `L`. `alloca` allocates, each load
loads, each store stores, `memCopy` copies or moves, `memSet` fills,
`ptrExpose` exposes and `ptrFromInt` turns an integer back into a pointer,
by its rule, under the policy and resolver that `L` gives;
`fieldAddr` moves its pointer to the field of the layout that `L` gives;
`globalAddr` gives the address of the global that `L` places;
every other op's rule is its rule in `Op.denote?`. -/
def Op.memDenote? [DecidableEq N] (lay : N → MemLayout) (ρ : Mem → N) (L : RunItems)
    [MonadMemory N (unitsOf lay) m] :
    (op : Op) → Option (HVector toType (Koan.sig (d := CoreDialect) op) →
      m (HVector toType (Koan.returnTypes (d := CoreDialect) op)))
  | .alloca k t c a n => some fun _ => allocaRule lay ρ k t c a n
  | .load _ w a n => some fun
    | .cons p .nil => loadRule lay ρ w a n p
  | .store _ w a n => some fun
    | .cons v (.cons p .nil) => storeRule lay ρ w a n v p
  | .loadPtr _ mp a n => some fun
    | .cons p .nil => loadPtrRule lay ρ mp a n p
  | .storePtr _ mp a n => some fun
    | .cons v (.cons p .nil) => storePtrRule lay ρ mp a n v p
  | .loadFloat _ e m a n => some fun
    | .cons p .nil => loadFloatRule lay ρ e m a n p
  | .storeFloat _ e m a n => some fun
    | .cons v (.cons p .nil) => storeFloatRule lay ρ e m a n v p
  | .memCopy k _ w n => some fun
    | .cons d (.cons s (.cons l .nil)) => memCopyRule lay ρ k w n d s l
  | .memSet _ v w n => some fun
    | .cons p (.cons x (.cons l .nil)) => memSetRule lay ρ v w n p x l
  | .ptrExpose n w => some fun
    | .cons p .nil => ptrExposeRule lay ρ L n w p
  | .ptrFromInt n w => some fun
    | .cons i .nil => ptrFromIntRule lay ρ L n w i
  | .fieldAddr s i _ w => some fun args => pure (fieldAddrResult (L.layout? s) i w args)
  | .globalAddr s _ => some fun _ => pure (globalAddrResult (L.globalAt ρ s))
  | .funcAddr s _ => some fun _ => pure (funcAddrResult (L.funcAt ρ s))
  | op => op.denote? (m := m)

/-- The rule of each core terminator, with memory: its rule in `Op.exit?`,
since no terminator touches memory. -/
def Op.memExit? (lay : N → MemLayout) (_ : Mem → N) [MonadMemory N (unitsOf lay) m] (op : Op) :
    Option (HVector toType (Koan.sig (d := CoreDialect) op) → m Exit) :=
  op.exit? (m := m)

/-- The core's semantics in a monad with memory, where a run's memories have
the entries `lay`, the run names the core's memories by `ρ` and gives each
op the items `L`: each op's rule with memory, and `z p` for an op `p` that
has none. An indirect call looks its callee up by the placed ids that
`funcaddr` gives (`RunItems.placeFunctions`). A call copies its `byval`
arguments and `sret` results at the places of its callee's signature
(`slotRule`, `byvalRule`, `sretRule`). -/
@[reducible] def memDenoteIn [DecidableEq N] (lay : N → MemLayout) (ρ : Mem → N) (L : RunItems)
    [MonadMemory N (unitsOf lay) m] (z : {α : Type} → Op → m α) : DialectDenote CoreDialect m :=
  { denoteWith (m := m) (fun op => op.memDenote? lay ρ L) (fun op => op.memExit? lay ρ) @z
      (L.placeFunctions ρ) with
    resultSlot := slotRule lay ρ L
    enterArg := byvalRule lay ρ L
    leaveResult := sretRule lay ρ L }

/-- A morphism that keeps choice, UB, loads and stores maps the rule of a
copy or a move in the one monad to the same rule in the other. -/
theorem memCopyRule_map {μ ν : Type → Type} [Monad μ] [Monad ν] [MonadChoice μ]
    [MonadChoice ν] [MonadUB μ] [MonadUB ν] (lay : N → MemLayout) (ρ : Mem → N)
    [MonadMemory N (unitsOf lay) μ] [MonadMemory N (unitsOf lay) ν] (φ : MonadMorphism μ ν)
    (hk : φ.KeepsChoiceUB)
    (hl : ∀ x p k al, φ.map (MonadMemory.load (m := μ) x p k al) = MonadMemory.load x p k al)
    (hs : ∀ x p us al, φ.map (MonadMemory.store (m := μ) x p us al) = MonadMemory.store x p us al)
    (k : CopyKind) (w n : Nat) (d s : PoisonOr Memory.Pointer) (l : PoisonOr (BitVec w)) :
    φ.map (memCopyRule (m := μ) lay ρ k w n d s l) = memCopyRule lay ρ k w n d s l := by
  have hc (len : Nat) : φ.map (copyLenRule (m := μ) lay ρ k n len d s) =
      copyLenRule lay ρ k n len d s := by
    unfold copyLenRule
    split
    · exact φ.map_pure _
    · match d, s with
      | .value d, .value s =>
        dsimp only
        split
        · exact hk.ub _
        · refine (φ.map_map _ _).trans (congrArg _ ?_)
          unfold copyUnits
          rw [φ.map_bind, hl]
          exact congrArg _ (funext fun _ => hs _ _ _ _)
      | .poison, _ | .value _, .poison => exact hk.ub _
  cases l with
  | value l => exact hc _
  | poison =>
    show φ.map (MonadChoice.choose w >>= _) = MonadChoice.choose w >>= _
    rw [φ.map_bind, hk.choose]
    exact congrArg _ (funext fun _ => hc _)

/-- A morphism between two monads with memory that keeps choice, UB,
allocation, loads and stores maps the core's semantics with memory in the
one to its semantics with memory in the other, op by op, when it maps what
an op with no rule does: `alloca` by its allocation, `load` by its UB and
its load, `store` by its UB and its store, `fieldAddr`, `globalAddr` and `funcAddr` by
their results, `ptrExpose` by its UB and its exposure, `ptrFromInt` by
turning its integer back into a pointer, and every other op by its rule.
Lifting through the state layer keeps allocation, loads, stores, exposing
and turning integers back into pointers (`MonadMorphism.state_alloc`,
`MonadMorphism.state_load`, `MonadMorphism.state_store`,
`MonadMorphism.state_expose`, `MonadMorphism.state_fromAddr`). -/
theorem memDenoteIn_mapsDenote [DecidableEq N] {μ ν : Type → Type} [Monad μ] [Monad ν] [MonadChoice μ]
    [MonadChoice ν] [MonadUB μ] [MonadUB ν] (lay : N → MemLayout) (ρ : Mem → N) (L : RunItems)
    [MonadMemory N (unitsOf lay) μ] [MonadMemory N (unitsOf lay) ν] (φ : MonadMorphism μ ν)
    (hk : φ.KeepsChoiceUB)
    (ha : ∀ x k size al, φ.map (MonadMemory.alloc (m := μ) x k size al) = MonadMemory.alloc x k size al)
    (hl : ∀ x p k al, φ.map (MonadMemory.load (m := μ) x p k al) = MonadMemory.load x p k al)
    (hs : ∀ x p us al, φ.map (MonadMemory.store (m := μ) x p us al) = MonadMemory.store x p us al)
    (he : ∀ x g P p, φ.map (MonadMemory.expose (m := μ) x g P p) = MonadMemory.expose x g P p)
    (hf : ∀ x k P i, φ.map (MonadMemory.fromAddr (m := μ) x k P i) = MonadMemory.fromAddr x k P i)
    (zm : {α : Type} → Op → μ α) (zn : {α : Type} → Op → ν α)
    (hz : ∀ {α : Type} (op : Op), φ.map (zm op : μ α) = zn op) :
    letI := memDenoteIn lay ρ L @zm
    letI := memDenoteIn lay ρ L @zn
    φ.MapsDenote (d := CoreDialect) :=
  have h : @MonadMorphism.MapsDenote μ ν _ _ φ CoreDialect _ _ (denoteIn @zm) (denoteIn @zn) :=
    denoteIn_mapsDenote φ hk @zm @zn hz
  @MonadMorphism.MapsDenote.mk μ ν _ _ φ CoreDialect _ _ (memDenoteIn lay ρ L @zm)
    (memDenoteIn lay ρ L @zn)
    (fun op args => by
      cases op with
      | alloca k t c a n => exact (φ.map_map _ _).trans (congrArg _ (ha _ _ _ _))
      | load o w a n =>
        match args with
        | .cons p .nil =>
          cases (p : PoisonOr Memory.Pointer) with
          | poison => exact hk.ub _
          | value q => exact (φ.map_map _ _).trans (congrArg _ (hl _ _ _ _))
      | store o w a n =>
        match args with
        | .cons v (.cons p .nil) =>
          cases (p : PoisonOr Memory.Pointer) with
          | poison => exact hk.ub _
          | value q => exact (φ.map_map _ _).trans (congrArg _ (hs _ _ _ _))
      | loadPtr o mp a n =>
        match args with
        | .cons p .nil =>
          cases (p : PoisonOr Memory.Pointer) with
          | poison => exact hk.ub _
          | value q => exact (φ.map_map _ _).trans (congrArg _ (hl _ _ _ _))
      | storePtr o mp a n =>
        match args with
        | .cons v (.cons p .nil) =>
          cases (p : PoisonOr Memory.Pointer) with
          | poison => exact hk.ub _
          | value q => exact (φ.map_map _ _).trans (congrArg _ (hs _ _ _ _))
      | loadFloat o e m a n =>
        match args with
        | .cons p .nil =>
          cases (p : PoisonOr Memory.Pointer) with
          | poison => exact hk.ub _
          | value q => exact (φ.map_map _ _).trans (congrArg _ (hl _ _ _ _))
      | storeFloat o e m a n =>
        match args with
        | .cons v (.cons p .nil) =>
          cases (p : PoisonOr Memory.Pointer) with
          | poison => exact hk.ub _
          | value q => exact (φ.map_map _ _).trans (congrArg _ (hs _ _ _ _))
      | memCopy k o w n =>
        match args with
        | .cons d (.cons s (.cons l .nil)) => exact memCopyRule_map lay ρ φ hk hl hs k w n d s l
      | memSet o v w n =>
        match args with
        | .cons p (.cons x (.cons l .nil)) => exact memSetRule_map lay ρ φ hk hs v w n p x l
      | ptrExpose n w =>
        match args with
        | .cons p .nil => exact ptrExposeRule_map lay ρ φ hk.ub he L n w p
      | ptrFromInt n w =>
        match args with
        | .cons i .nil => exact ptrFromIntRule_map lay ρ φ hf L n w i
      | fieldAddr | globalAddr | funcAddr => exact φ.map_pure _
      | _ =>
        exact @MonadMorphism.MapsDenote.denote μ ν _ _ φ CoreDialect _ _ (denoteIn @zm)
          (denoteIn @zn) h _ args)
    (@MonadMorphism.MapsDenote.exit μ ν _ _ φ CoreDialect _ _ (denoteIn @zm) (denoteIn @zn) h)
    (pickIn_map φ hk (L.placeFunctions ρ) @zm @zn @hz)
    (slotRule_map lay ρ φ hk L ha) (byvalRule_map lay ρ φ hk L ha hl hs)
    (sretRule_map lay ρ φ hk L hl hs)

/-- The core's semantics with memory: in the state layer over the set monad,
each op runs by its rule with memory, assembly by the projection of every
world (`Koan.Core.AsmPrimitive`), and an op with no rule has no outcome. -/
@[instance_reducible] def memDenoteAt [DecidableEq N] (lay : N → MemLayout) (ρ : Mem → N)
    (L : RunItems) : DialectDenote CoreDialect (StateT (Memory.Memories N (unitsOf lay)) SetM) :=
  let base := memDenoteIn lay ρ L fun _ _ _ => False
  { base with denote op args := match op, args with
      | .asmBlock b ts rs, args => asmMemoryStep ρ b ts rs args
      | op, args => base.denote op args }

end

end Koan.Core

namespace Koan

/-- The core dialect's semantics with memory, at each layout and naming of
its memories. -/
instance Core.instDialectMemDenote : DialectMemDenote CoreDialect :=
  ⟨fun lay ρ L => Core.memDenoteAt lay ρ L⟩

namespace Core

/-- Each core op that touches no memory and reads no item of the run, every
core op but `alloca`, the loads and stores, `fieldAddr`, `globalAddr`, `funcAddr`,
the indirect calls, `memCopy`, `memSet`, `ptrExpose`, `ptrFromInt` and `asmBlock`, runs
with memory by its rule in the set monad and keeps the memories, at every
layout, naming and record of items. Lifting into the layer keeps choice and
UB, and maps an op with no rule to one with no outcome. -/
theorem Op.liftsSetM (op : Op) (hm : op.touchesMemory = false) (hi : op.readsItems = false) :
    OpLiftsSetM (d := CoreDialect) op := by
  intro N _ lay ρ L args
  have h := denoteIn_mapsDenote (MonadMorphism.liftState SetM (Memory.Memories N (unitsOf lay)))
    (MonadMorphism.liftState_keeps _ fun r f => SetM.ub_bind r f) (fun _ _ => False)
    (fun _ _ _ => False) fun _ => by
      funext S e
      exact propext ⟨fun h => by rcases h with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> exact h, False.elim⟩
  obtain ⟨hd, he, hp⟩ := h
  cases op with
  | alloca | load | store | loadPtr | storePtr | loadFloat | storeFloat | memCopy | memSet
  | ptrExpose | ptrFromInt | asmBlock => cases hm
  | fieldAddr | globalAddr | funcAddr | callIndirect | tailCallIndirect => cases hi
  | _ => exact ⟨(hd _ args).symm, (he _ args).symm, fun ok => (hp _ ok args).symm⟩

/-- The exit of every core op is tied: the terminators run by their rule in
the set monad, and every other op, the tail calls among them, has no exit. -/
theorem Op.exitLiftsSetM (op : Op) : OpExitLiftsSetM (d := CoreDialect) op := by
  intro N _ lay ρ L args
  have h := denoteIn_mapsDenote (MonadMorphism.liftState SetM (Memory.Memories N (unitsOf lay)))
    (MonadMorphism.liftState_keeps _ fun r f => SetM.ub_bind r f) (fun _ _ => False)
    (fun _ _ _ => False) fun _ => by
      funext S e
      exact propext ⟨fun h => by rcases h with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> exact h, False.elim⟩
  obtain ⟨_, he, _⟩ := h
  exact (he _ args).symm

end Core

end Koan
