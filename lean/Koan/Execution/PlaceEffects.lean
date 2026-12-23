import Koan.Execution.EffectLaws
import Koan.Execution.Summary
import Koan.Execution.CallPlaces
import Koan.Execution.SummaryClean
import Koan.Execution.MemoryTotal
import Koan.Execution.MemoryFree

/-!
# The effects of a signature's places

A call runs its dialect's hooks at the places of its callee's signature: it
makes a slot for a result, gives its callee an argument, and gives the call
its result (`DialectDenote.resultSlot`, `enterArg` and `leaveResult`). Those
hooks may end in UB, give poison, or touch memory, so a summary that leaves
such an effect out must be able to show that no hook at a place of the
callee declares it. A dialect states each place's effects in
`DialectEffects.placeEffects`, and the summary joins them over the callee's
signature (`Func.signatureEffects`), beside the effects of its ops.

This section states the obligations those declarations carry, as the
section on effect obligations states those of an op's own rule
(ADR-2026-11-09-1541):

* _no may-UB_: where a place leaves out may-UB, none of its hooks ends in
  UB, from any memories;
* _no may produce poison_: where a place leaves out may produce poison, its
  slot holds no poison, a callee receiving an argument with no poison
  receives none, and a call with a clean slot and a clean result gives a
  clean result.

A dialect whose hooks are the defaults meets them whatever its places
declare (`LawfulDialectPlaces.of_hooksDefault`): doing nothing never ends in
UB and never makes poison. The composition lemmas below carry these
obligations to a whole signature, one place at a time, and then to a call:
that is how the soundness of function summaries no longer assumes the
default hooks (stage 3d-1 of #53, the human's Q4 A ruling of 2026-12-05).
-/

namespace Koan

open SetM Memory

variable {d : Dialect} [TyDenote d.Ty] [TyPoison d.Ty] [DialectSignature d]
  [DialectEffects d]

/-- A dialect's hooks at the places of a signature are sound in their
effects, in a run that names the dialect's memories: a place that leaves
out may-UB never ends in UB there, and one that leaves out may produce
poison gives no poison on operands with none. -/
class LawfulDialectPlaces (d : Dialect) [TyDenote d.Ty] [TyPoison d.Ty] [DialectSignature d]
    [DialectEffects d] (Mem : Type) (unit : Mem → Nat) [DecidableEq Mem]
    [DialectDenote d (StateT (Memories Mem unit) SetM)] : Prop where
  /-- Where a place leaves out may-UB, none of its hooks ends in UB. -/
  neverUB : ∀ (as : List Attr) (t : d.Ty), (placeEffects (d := d) as t).mayUB = false →
    NoUB (DialectDenote.resultSlot (d := d)
        (m := StateT (Memories Mem unit) SetM) as t) ∧
      (∀ x : toType t, NoUB (DialectDenote.enterArg (d := d)
        (m := StateT (Memories Mem unit) SetM) as t x)) ∧
      (∀ (slot : Option (toType t)) (x : toType t),
        NoUB (DialectDenote.leaveResult (d := d)
          (m := StateT (Memories Mem unit) SetM) as t slot x))
  /-- Where a place leaves out may produce poison, its hooks give no poison
  on operands with none. -/
  noPoison : ∀ (as : List Attr) (t : d.Ty), (placeEffects (d := d) as t).mayPoison = false →
    (∀ S o S', DialectDenote.resultSlot (d := d)
        (m := StateT (Memories Mem unit) SetM) as t S (.ok (o, S')) →
      ∀ v, o = some v → ¬ TyPoison.IsPoison v) ∧
      (∀ x S y S', DialectDenote.enterArg (d := d)
        (m := StateT (Memories Mem unit) SetM) as t x S (.ok (y, S')) →
        ¬ TyPoison.IsPoison x → ¬ TyPoison.IsPoison y) ∧
      (∀ slot x S y S', DialectDenote.leaveResult (d := d)
        (m := StateT (Memories Mem unit) SetM) as t slot x S (.ok (y, S')) →
        (∀ v, slot = some v → ¬ TyPoison.IsPoison v) → ¬ TyPoison.IsPoison x →
        ¬ TyPoison.IsPoison y)

/-- A dialect whose hooks are the defaults meets the obligations on their
places, whatever its places declare: doing nothing never ends in UB and
never makes poison. -/
theorem LawfulDialectPlaces.of_hooksDefault {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem]
    [DialectDenote d (StateT (Memories Mem unit) SetM)]
    (h : HooksDefault d (StateT (Memories Mem unit) SetM)) :
    LawfulDialectPlaces d Mem unit := by
  refine ⟨?_, ?_⟩
  · intro as t _
    have hpure : ∀ {α : Type} (a : α),
        NoUB (pure a : StateT (Memories Mem unit) SetM α) :=
      fun _ _ _ hh => nomatch hh
    refine ⟨?_, ?_, ?_⟩
    · rw [h.resultSlot as t]; exact hpure none
    · intro x; rw [h.enterArg as t x]; exact hpure x
    · intro slot x; rw [h.leaveResult as t slot x]; exact hpure x
  · intro as t _
    refine ⟨?_, ?_, ?_⟩
    · intro S o S' hh v hov
      rw [h.resultSlot as t] at hh
      cases hov
      exact nomatch hh
    · intro x S y S' hh hx
      rw [h.enterArg as t x] at hh
      have hy : y = x := by
        injection hh with hpair
        exact congrArg Prod.fst hpair
      subst hy
      exact hx
    · intro slot x S y S' hh _ hx
      rw [h.leaveResult as t slot x] at hh
      have hy : y = x := by
        injection hh with hpair
        exact congrArg Prod.fst hpair
      subst hy
      exact hx

/-! # Whole signatures -/

omit [TyDenote d.Ty] [TyPoison d.Ty] [DialectSignature d] in
/-- A place leaves out may-UB when the signature it heads does: the join of
a place's effects and the rest's has may-UB only if either does. -/
theorem signatureEffectsOf_head_noUB {as : List Attr} {ass : List (List Attr)} {t : d.Ty}
    {ts : List d.Ty}
    (h : (signatureEffectsOf (d := d) (as :: ass) (t :: ts)).mayUB = false) :
    (placeEffects (d := d) as t).mayUB = false ∧
      (signatureEffectsOf (d := d) ass ts).mayUB = false := by
  simpa [signatureEffectsOf, Effects.join, Effects.callerView, Bool.or_eq_false_iff] using h

omit [TyDenote d.Ty] [TyPoison d.Ty] [DialectSignature d] in
/-- A place leaves out may produce poison when the signature it heads does. -/
theorem signatureEffectsOf_head_noPoison {as : List Attr} {ass : List (List Attr)} {t : d.Ty}
    {ts : List d.Ty}
    (h : (signatureEffectsOf (d := d) (as :: ass) (t :: ts)).mayPoison = false) :
    (placeEffects (d := d) as t).mayPoison = false ∧
      (signatureEffectsOf (d := d) ass ts).mayPoison = false := by
  simpa [signatureEffectsOf, Effects.join, Effects.callerView, Bool.or_eq_false_iff] using h

omit [TyDenote d.Ty] [TyPoison d.Ty] [DialectSignature d] in
/-- A place touches no memory when the signature it heads touches none. -/
theorem signatureEffectsOf_head_noMemory {as : List Attr} {ass : List (List Attr)} {t : d.Ty}
    {ts : List d.Ty}
    (h : (signatureEffectsOf (d := d) (as :: ass) (t :: ts)).TouchesNoMemory) :
    (placeEffects (d := d) as t).TouchesNoMemory ∧
      (signatureEffectsOf (d := d) ass ts).TouchesNoMemory := by
  have hhead : ((placeEffects (d := d) as t).callerView.join
      (signatureEffectsOf (d := d) ass ts)).TouchesNoMemory := h
  refine ⟨fun x => ⟨fun hr => (hhead x).1 (MemSet.has_join.2 (.inl hr)), fun hw =>
      (hhead x).2.1 (MemSet.has_join.2 (.inl hw)), fun ha =>
      (hhead x).2.2 (MemSet.has_join.2 (.inl ha))⟩,
    fun x => ⟨fun hr => (hhead x).1 (MemSet.has_join.2 (.inr hr)), fun hw =>
      (hhead x).2.1 (MemSet.has_join.2 (.inr hw)), fun ha =>
      (hhead x).2.2 (MemSet.has_join.2 (.inr ha))⟩⟩

/-- The slots of a call hold no poison: each slot is empty, or a value with
no poison. -/
def SlotsClean (slots : List (Option (DVal d))) : Prop :=
  ∀ o ∈ slots, ∀ v, o = some v → ¬ TyPoison.IsPoison v.2

omit [DialectSignature d] [DialectEffects d] in
/-- The slots after the first of a clean list are clean. -/
theorem SlotsClean.tail {slots : List (Option (DVal d))} (h : SlotsClean slots) :
    SlotsClean slots.tail :=
  fun o ho => h o (List.mem_of_mem_tail ho)

omit [DialectSignature d] [DialectEffects d] in
/-- A slot that a call reads out of a clean list holds no poison: the head
of a clean list is clean, and so is empty. -/
theorem SlotsClean.headD [DecidableEq d.Ty] :
    ∀ {slots : List (Option (DVal d))}, SlotsClean slots →
      ∀ (t : d.Ty) (v : toType t), slotAt t (slots.headD none) = some v → ¬ TyPoison.IsPoison v
  | [], _, t, v, hv => by simp [slotAt] at hv
  | s :: _, h, t, v, hv => by
    rcases s with _ | ⟨t', y⟩
    · simp [List.headD, slotAt] at hv
    · have hsv : ¬ TyPoison.IsPoison y := h (some ⟨t', y⟩) List.mem_cons_self ⟨t', y⟩ rfl
      simp only [List.headD_cons, slotAt] at hv
      split at hv
      · rename_i ht
        cases hv
        subst ht
        exact hsv
      · cases hv


omit [TyPoison d.Ty] [DialectSignature d] in
/-- The empty set touches no memory. -/
theorem Effects.TouchesNoMemory_empty {Mem : Type} :
    ({} : Effects Mem).TouchesNoMemory := by
  intro x
  apply And.intro
  · exact fun h => nomatch h
  · apply And.intro <;> exact fun h => nomatch h

omit [TyDenote d.Ty] [TyPoison d.Ty] [DialectSignature d] in
/-- A signature all of whose places declare no effect has no effect. -/
theorem signatureEffectsOf_of_empty : ∀ (ass : List (List Attr)) (ts : List d.Ty),
    (∀ as ∈ ass, ∀ t : d.Ty, placeEffects (d := d) as t = {}) →
    signatureEffectsOf (d := d) ass ts = {}
  | as :: ass, t :: ts, h => by
    rw [signatureEffectsOf, h as List.mem_cons_self t,
      signatureEffectsOf_of_empty ass ts fun a ha => h a (List.mem_cons_of_mem _ ha)]
    rfl
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl

omit [TyDenote d.Ty] [TyPoison d.Ty] [DialectSignature d] in
/-- A function each of whose places declares no effect has no signature
effects. -/
theorem Func.signatureEffects_of_empty {f : Func d}
    (hp : ∀ as ∈ f.paramAttrsAll, ∀ t : d.Ty, placeEffects (d := d) as t = {})
    (hr : ∀ as ∈ f.resultAttrsAll, ∀ t : d.Ty, placeEffects (d := d) as t = {}) :
    f.signatureEffects = {} := by
  rw [Func.signatureEffects,
    signatureEffectsOf_of_empty f.paramAttrsAll (f.params.map (·.2)) hp,
    signatureEffectsOf_of_empty f.resultAttrsAll f.results hr]
  rfl


/-- A dialect whose hooks do the defaults at the places of a signature is
lawful at the places of every naming. -/
theorem LawfulDialectPlaces.of_memHooksDefault [DialectMemDenote d]
    [DecidableEq d.Ty] (h : MemHooksDefault d) :
    ∀ {N : Type} [DecidableEq N] (lay : N → MemLayout)
      (ρ : DialectEffects.Mem d → N) (L : RunItems),
      letI := DialectMemDenote.denoteAt (d := d) lay ρ L
      LawfulDialectPlaces d N (unitsOf lay) := by
  intro N _ lay ρ L
  letI := DialectMemDenote.denoteAt (d := d) lay ρ L
  exact LawfulDialectPlaces.of_hooksDefault (h lay ρ L)
end Koan
