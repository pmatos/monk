import Koan.Core.AsmOrdinaryFinite
import Koan.Sum.EffectLaws
import Koan.Core.Lawful
import Koan.Execution.MemoryFreeReplace
import KoanTest.OverCore

/-!
Tests of refinement for a dialect whose ops are monotone only at valid op
instances (pmatos/funk#99, `docs/decisions/semantics-refinement.md#the-ops-a-run-reaches`).

The probe dialect has one op over the core dialect's integers, `id w` at
`iN` with `N = w`, and no text format. It gives its operand back at
every width that validation accepts. At `i0`, which validation rejects,
it gives a value for poison and poison for a value, so it is not
monotone there (`probe0_not_monotone`). Its poison class is an
exception, so the poison obligations ask only that it be total and
monotone at valid instances, and it meets them: the probe dialect is
lawful, and its sum with the core dialect, `CoreProbe`, is lawful in its
classes with memory. The core's `alloca` has no rule in the set monad, so
neither the core nor the sum meets the lawful class there.

The refinement engine once asked monotonicity at every op instance,
valid or not, which `CoreProbe` does not meet (`coreProbe_not_monotone`).
It now asks it only of the ops that a run can reach. So `CoreProbe` gets
both function-level refinement theorems, for every function of every
valid module, by the lawful classes alone: on refined arguments, over its
runs with memory (`coreProbe_args`), and on replacing a callee's body, with
memory: under a bound on the new callee's runs (`coreProbe_memReplaceBody`),
and with no bound for a callee with finitely many argument vectors that
touches no memory (`coreProbe_replaceBody`). Neither asks that the ops have
finitely many outcomes, which `CoreProbe` does not prove; these are the
forms that such a dialect uses. Each op of the sum that declares no memory
effect ignores the memories, since it runs by its rule in the set monad
and keeps them, or it is `fieldAddr`, `globalAddr` or `funcAddr`, which gives its
result at once and keeps them (`coreProbe_opsIgnoreMemory`).
-/

namespace KoanTest.Probe

/-- An op instance of the probe dialect: `id w` at `iN` with `N = w`. -/
inductive Op where
  | id (w : Nat)
  deriving Repr, DecidableEq

end KoanTest.Probe

namespace KoanTest

open Koan

/-- The probe dialect: its op, over the core dialect's types. -/
abbrev ProbeDialect : Dialect := OverCore Probe.Op

namespace Probe

/-- The operand types of a probe op. -/
def Op.sig : Op → List (Core.Ty ⊕ Empty)
  | .id w => [.inl (.int w)]

/-- The result types of a probe op. -/
def Op.returnTypes : Op → List (Core.Ty ⊕ Empty)
  | .id w => [.inl (.int w)]

instance : DialectSignature ProbeDialect where
  sig := Op.sig
  returnTypes := Op.returnTypes
  isTerminator _ := false
  succCount _ := 0

/-- The probe dialect accepts the types that the core dialect accepts, and
has no rule of its own. -/
instance : DialectValidation ProbeDialect where
  validTy := OverCore.ValidTy
  symbolRefs _ := []
  validOp _ _ := True
  validFunc _ _ _ := True

/-- A probe op states its own rule for poison, and declares every effect:
at `i0`, which validation rejects, it gives poison for a value. The probe
dialect has no memory of its own: its memories are the core's. -/
instance : DialectEffects ProbeDialect :=
  ⟨DialectEffects.Mem CoreDialect ⊕ Empty, fun _ => .exception, fun _ => .all, fun _ => none,
    fun _ _ => {}⟩

/-- The probe dialect's memories are the core's, and none of its own. -/
instance : DialectMemOver CoreDialect (Ext Op) := ⟨Empty, id, id, fun _ => rfl, fun _ => rfl⟩

/-- The rule of `id`: the operand, at a width above zero; at `i0`, a
value for poison and poison for a value. -/
def idValue : (w : Nat) → PoisonOr (BitVec w) → PoisonOr (BitVec w)
  | 0, .value _ => .poison
  | 0, .poison => .value 0
  | _ + 1, a => a

/-- The rule of each probe op, in the set monad. -/
def Op.denote : (op : Op) → HVector toType (Koan.sig (d := ProbeDialect) op) →
    SetM (HVector toType (Koan.returnTypes (d := ProbeDialect) op))
  | .id w, .cons a .nil => pure (.cons (idValue w a) .nil)

/-- No probe op is a terminator, so no probe op has an exit. -/
instance : DialectDenote ProbeDialect SetM where
  denote := Op.denote
  exit _ _ := fun _ => False
  pick _ _ _ := fun _ => False

/-- No probe op calls a function. -/
instance : DialectCall ProbeDialect where
  callee? _ := none

/-- No probe op touches memory: at every naming of its memories, it runs by
its rule in the set monad and keeps the memories. -/
instance : DialectMemDenote ProbeDialect := DialectMemDenote.ofSetM

/-- The probe dialect's semantics with memory lifts its semantics in the set
monad. -/
instance : LiftsSetM ProbeDialect := DialectMemDenote.ofSetM_liftsSetM

/-- A valid probe op instance has a width above zero. -/
theorem pos_of_typesValid {w : Nat} (h : TypesValid (d := ProbeDialect) (.id w)) : 0 < w :=
  (h.1 (.inl (.int w)) List.mem_cons_self).1

/-- `id` is total at every width. -/
theorem id_total (w : Nat) : OpTotal (d := ProbeDialect) (.id w) := fun
  | .cons _ .nil => ⟨fun _ => ⟨_, rfl⟩, fun h => nomatch h⟩

/-- `id` is monotone at every width above zero. -/
theorem id_monotone (w : Nat) : OpMonotone (d := ProbeDialect) (.id (w + 1)) := by
  intro args args' h
  refine ⟨fun _ => ?_, fun h => nomatch h⟩
  match args, args', h with
  | .cons a .nil, .cons a' .nil, ⟨ha, _⟩ =>
    intro e he
    subst he
    exact ⟨_, rfl, ha, trivial⟩

/-- The probe dialect is lawful: its valid op instances are total and
monotone, and it has no op that propagates poison. -/
instance lawful : LawfulDialectPoison ProbeDialect where
  poison_isRefinedBy {t} := match t with
    | .inl _ => fun _ => Core.Ty.poison_isRefinedBy
    | .inr t => t.elim
  propagates _ _ h := nomatch h
  returnsOnDefined _ _ h := nomatch h
  total | .id w, _, _ => id_total w
  pickTotal _ _ h := nomatch h
  pickMonotone _ _ h := nomatch h
  monotone
    | .id w, hv, _ => by
      have hw := pos_of_typesValid hv
      obtain ⟨n, rfl⟩ : ∃ n, w = n + 1 := ⟨w - 1, by omega⟩
      exact id_monotone n
  hooksTotal := HooksTotal.of_default
    ⟨fun _ t => by cases t <;> rfl, fun _ t _ => by cases t <;> rfl,
      fun _ t _ _ => by cases t <;> rfl⟩
  hooksMonotone := HooksMonotone.of_default
    ⟨fun _ t => by cases t <;> rfl, fun _ t _ => by cases t <;> rfl,
      fun _ t _ _ => by cases t <;> rfl⟩

/-- The probe dialect is lawful in its effects: it declares every effect,
so the obligations ask nothing of may-UB, poison or control, and it touches
no memory. -/
instance lawfulEffects : LawfulDialectEffects ProbeDialect where
  neverUB _ _ _ h := nomatch h
  makesNoPoison _ _ _ h := nomatch h
  notControl _ h := nomatch h
  writesNot := DialectMemDenote.ofSetM_writesNot
  readsNot := DialectMemDenote.ofSetM_readsNot
  allocatesNot := DialectMemDenote.ofSetM_allocatesNot

/-- The probe dialect is lawful in its totality: it is lawful, and it lifts
the set monad, so `id` has an outcome from any memories. -/
instance lawfulTotal : LawfulDialectTotal ProbeDialect := LawfulDialectTotal.ofLawful

/-- The probe dialect is lawful in its monotonicity: it is lawful, and it
lifts the set monad, so `id` is monotone with memory at each valid
instance. -/
instance lawfulMonotone : LawfulDialectMonotone ProbeDialect := LawfulDialectMonotone.ofLawful

/-- The probe dialect is lawful in its poison with memory: it is lawful, and
it lifts the set monad. -/
instance lawfulMemPoison : LawfulDialectMemPoison ProbeDialect := LawfulDialectMemPoison.ofLawful

end Probe

/-- The sum of the core dialect and the probe dialect. -/
abbrev CoreProbe : Dialect := CoreSum Probe.Op

/-- The sum is lawful in its effects, since both sides are. -/
instance coreProbe_lawfulEffects : LawfulDialectEffects CoreProbe :=
  Dialect.sum.lawfulEffects fun _ h => h

/-- The sum is lawful in its totality, since both sides are. -/
instance coreProbe_lawfulTotal : LawfulDialectTotal CoreProbe :=
  Dialect.sum.lawfulTotal fun _ h => h

/-- The sum is lawful in its poison with memory, since both sides are. -/
instance coreProbe_lawfulMemPoison : LawfulDialectMemPoison CoreProbe :=
  Dialect.sum.lawfulMemPoison fun _ h => h

/-- The extension is checked against the core's ordinary interpreter, whose
reachable entries are unconditionally monotone. Assembly has a separate law. -/
local instance : DialectMemDenote CoreDialect := Core.ordinaryMemory
local instance : LawfulDialectMonotone CoreDialect := Core.ordinary_lawfulMonotone

instance coreProbe_lawfulMonotone : LawfulDialectMonotone CoreProbe :=
  Dialect.sum.lawfulMonotone fun _ h => h

/-- `id` at `i0` is not a valid op instance. -/
theorem probe0_not_typesValid : ¬ TypesValid (d := CoreProbe) (.inr (.id 0)) :=
  fun h => absurd (h.1 (.inl (.int 0)) List.mem_cons_self).1 (by decide)

/-- `id` at `i0` is not monotone: on poison it gives a value, and on
a value, which refines poison, it gives poison, which does not refine
that value. -/
theorem probe0_not_monotone : ¬ OpMonotone (d := CoreProbe) (.inr (.id 0)) := by
  intro h
  obtain ⟨e, he, hr⟩ :=
    (h (.cons .poison .nil) (.cons (.value 0) .nil) ⟨trivial, trivial⟩).1 rfl _ rfl
  subst he
  exact hr.1

/-- So `CoreProbe` does not meet the hypothesis that the engine asked
before: monotonicity of every op with no callee, at every op instance. -/
theorem coreProbe_not_monotone :
    ¬ ∀ op : CoreProbe.Op, callee? op = none → OpMonotone op :=
  fun h => probe0_not_monotone (h (.inr (.id 0)) rfl)

/-- Refined arguments, with memory, for every function of a module of
`CoreProbe` whose functions are all valid, wherever a run names the sum's
memories, by the class of monotonicity with memory alone. -/
theorem coreProbe_args {ctx : ModuleContext CoreProbe} {M : Module CoreProbe}
    (hv : ∀ g ∈ M.funcs, g.Valid ctx) {f : Func CoreProbe} (hf : f ∈ M.funcs) {N : Type}
    [DecidableEq N] (lay : N → MemLayout) (ρ : DialectEffects.Mem CoreProbe → N) (L : RunItems)
    {a a' : HVector toType (f.params.map (·.2))} (ha : a.Forall₂ TyRefinement.IsRefinedBy a') :
    observable (f.memRuns lay ρ L M a) ⊑ observable (f.memRuns lay ρ L M a') :=
  Func.memRuns_args_isRefinedBy_of_lawful lay ρ L hv hf ha

/-- A type of the sum, a core type, with finitely many values. -/
def Finite : CoreProbe.Ty → Prop
  | .inl t => t.Finite
  | .inr t => t.elim

/-- Every vector of values of the sum's types, which are the core's, each
with finitely many values. -/
def argVectors : (ts : List CoreProbe.Ty) → (∀ t ∈ ts, Finite t) → List (HVector toType ts)
  | [], _ => [.nil]
  | .inl t :: ts, h => (t.values (h _ List.mem_cons_self)).flatMap fun v =>
    (argVectors ts fun u hu => h u (List.mem_cons_of_mem _ hu)).map (.cons v)
  | .inr t :: _, _ => t.elim

/-- `argVectors ts` holds every vector of values of the types `ts`, each
with finitely many values. -/
theorem mem_argVectors : ∀ {ts : List CoreProbe.Ty} (h : ∀ t ∈ ts, Finite t)
    (a : HVector toType ts), a ∈ argVectors ts h
  | [], _, .nil => List.mem_singleton_self _
  | .inl _ :: _, _, .cons v a => List.mem_flatMap.2 ⟨v, Core.Ty.mem_values _ v,
      List.mem_map_of_mem (mem_argVectors _ a)⟩
  | .inr t :: _, _, _ => t.elim

/-- Each op of `CoreProbe` ignores the memories, at every layout and
naming: a core op and a probe op each run by their rule in the set monad and
keep the memories, and `fieldAddr`, `globalAddr` and `funcAddr` give their results at
once and keep them. -/
theorem coreProbe_opsIgnoreMemory {N : Type} [DecidableEq N] (lay : N → MemLayout)
    (ρ : DialectEffects.Mem CoreProbe → N) (L : RunItems) :
    letI := DialectMemDenote.denoteAt (d := CoreProbe) lay ρ L
    OpsIgnoreMemory CoreProbe N (unitsOf lay) := by
  refine ⟨fun op hop h => ?_, fun op hc => ?_⟩
  · match op, hop, h with
      | .inl o, own, h =>
        exact Dialect.sum.ownRuleHas_inl lay ρ L (fun f _ h => IgnoresMemory.map f h)
          ((Core.ordinary_opsIgnoreMemory lay _ L).1 o own (Effects.TouchesNoMemory.of_map (f := Sum.inl) h))
      | .inr o, _, _ =>
        exact Dialect.sum.ownRuleHas_inr lay ρ L
          (OwnRuleHas.ofLifts (LiftsSetM.opLifts (d := ProbeDialect) o) lay ρ L IgnoresMemory.lift)
  · cases op with
    | inl o =>
      intro h ok args
      exact (Core.ordinary_opsIgnoreMemory lay (ρ ∘ Sum.inl) L).2 o hc
        (Effects.TouchesNoMemory.of_map (f := Sum.inl) h) ok (HVector.ofSum args)
    | inr o => exact nomatch hc

/-- A call of `CoreProbe` does the default at the places of a signature:
neither side names a hook. -/
theorem coreProbe_memHooksDefault : MemHooksDefault CoreProbe :=
  Dialect.sum.memHooksDefault Core.ordinary_memHooksDefault fun lay ρ L => by
    letI := DialectMemDenote.denoteAt (d := CoreDialect.over (Ext Probe.Op)) lay ρ L
    refine ⟨fun _ t => ?_, fun _ t _ => ?_, fun _ t _ _ => ?_⟩ <;> cases t <;>
      first | rfl | exact funext fun S => SetM.pure_bind _ fun b => (pure (b, S) : SetM _)

/-- Congruence in the callee, with memory, for every valid module of
`CoreProbe` and a callee with no pointer parameter that reaches no memory
before or after, wherever a run names the sum's memories, by the
lawful class alone, with no bound, whatever the new body. The core's
congruence kept this form, by the human's ruling on pmatos/funk#373, until pmatos/funk#214 gave
it one that asks no finitely many argument vectors. -/
theorem coreProbe_replaceBody {N : Type} [DecidableEq N] (lay : N → MemLayout)
    (ρ : DialectEffects.Mem CoreProbe → N) (L : RunItems) {M : Module CoreProbe} (hM : M.Valid)
    {g : Func CoreProbe} (hg : g ∈ M.funcs) (hfin : ∀ t ∈ g.params.map (·.2), Finite t)
    (b : Region CoreProbe) (hold : M.table.ReachesNoMemory g.name)
    (hmem : (M.replaceBody g.name b).table.ReachesNoMemory g.name)
    (h : g.memRuns lay ρ L M ⊑ (g.replaceBody g.name b).memRuns lay ρ L (M.replaceBody g.name b))
    {f : Func CoreProbe} (hf : f ∈ M.funcs) :
    f.memRuns lay ρ L M ⊑ (f.replaceBody g.name b).memRuns lay ρ L (M.replaceBody g.name b) :=
  Func.memRuns_replaceBody_isRefinedBy_of_memRuns lay ρ
    L (MemHooksMonotone.of_default coreProbe_memHooksDefault)
      (MemHooksDefault.on coreProbe_memHooksDefault _)
    (PlacesIgnoreMemory.of_memHooksDefault coreProbe_memHooksDefault lay ρ L)
    (Dialect.sum.isRefinedBy_refl (e := Ext Probe.Op) Core.Ty.isRefinedBy_refl
      fun {t} => Empty.elim t)
    (Dialect.sum.isRefinedBy_trans (e := Ext Probe.Op) Core.Ty.isRefinedBy_trans
      fun {t} => Empty.elim t)
    (coreProbe_opsIgnoreMemory lay ρ L) hM hg b ⟨argVectors _ hfin, mem_argVectors hfin⟩ hold hmem
    h hf

/-- Congruence in the callee, with memory, for every valid module of
`CoreProbe`, wherever a run names the sum's memories, by the class of
monotonicity with memory alone, when the new callee's runs from given
memories refine the old one's and are bounded. -/
theorem coreProbe_memReplaceBody {N : Type} [DecidableEq N] (lay : N → MemLayout)
    (ρ : DialectEffects.Mem CoreProbe → N) (L : RunItems) {M : Module CoreProbe} (hM : M.Valid)
    {g : Func CoreProbe} (hg : g ∈ M.funcs) (b : Region CoreProbe)
    (hbound : letI := DialectMemDenote.denoteAt (d := CoreProbe) lay ρ L
      ∃ B, ((g.replaceBody g.name b).memRunsFrom (Mem := N) (unit := unitsOf lay)
        (M.replaceBody g.name b)).BoundedBy B)
    (h : letI := DialectMemDenote.denoteAt (d := CoreProbe) lay ρ L;
      g.memRunsFrom (Mem := N) (unit := unitsOf lay) M ⊑
        (g.replaceBody g.name b).memRunsFrom (Mem := N) (unit := unitsOf lay)
          (M.replaceBody g.name b))
    {f : Func CoreProbe} (hf : f ∈ M.funcs) :
    f.memRuns lay ρ L M ⊑ (f.replaceBody g.name b).memRuns lay ρ L (M.replaceBody g.name b) :=
  (Func.memRuns_replaceBody_isRefinedBy_of_bound lay ρ L (MemHooksMonotone.of_default coreProbe_memHooksDefault)
      (MemHooksDefault.on coreProbe_memHooksDefault _)
    (Dialect.sum.isRefinedBy_refl (e := Ext Probe.Op) Core.Ty.isRefinedBy_refl
      fun {t} => Empty.elim t)
    (Dialect.sum.isRefinedBy_trans (e := Ext Probe.Op) Core.Ty.isRefinedBy_trans
      fun {t} => Empty.elim t)
    hM hg b hbound h hf).2

/-! # Axioms -/

/-- info: 'Koan.Func.OpsMonotone.enter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Koan.Func.OpsMonotone.enter

/-- info: 'Koan.Func.OpsMonotone.jump' depends on axioms: [propext] -/
#guard_msgs in #print axioms Koan.Func.OpsMonotone.jump

/-- info: 'Koan.CallsRefined.callee_allowed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Koan.CallsRefined.callee_allowed

/-- info: 'Koan.CallsRefined.callee_allowedBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Koan.CallsRefined.callee_allowedBelow

/-- info: 'Koan.Func.Valid.opsMonotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Koan.Func.Valid.opsMonotone

/-- info: 'Koan.Func.runs_args_isRefinedBy_of_lawful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Koan.Func.runs_args_isRefinedBy_of_lawful

/-- info: 'Koan.Func.memRuns_args_isRefinedBy_of_lawful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Koan.Func.memRuns_args_isRefinedBy_of_lawful

/-- info: 'Koan.Func.runs_replaceBody_isRefinedBy_of_lawful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Koan.Func.runs_replaceBody_isRefinedBy_of_lawful

/-- info: 'Koan.Core.opsMonotone_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Koan.Core.opsMonotone_all

/-- info: 'KoanTest.probe0_not_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KoanTest.probe0_not_monotone

/-- info: 'KoanTest.coreProbe_not_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KoanTest.coreProbe_not_monotone

/-- info: 'KoanTest.coreProbe_args' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KoanTest.coreProbe_args

/-- info: 'KoanTest.coreProbe_opsIgnoreMemory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KoanTest.coreProbe_opsIgnoreMemory

/-- info: 'KoanTest.coreProbe_replaceBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KoanTest.coreProbe_replaceBody

/-- info: 'KoanTest.coreProbe_memReplaceBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KoanTest.coreProbe_memReplaceBody

end KoanTest
