import Koan.Sum.Names
import Koan.Core.Text
import Koan.Core.Validation

/-!
The core dialect writes bare words: no name of a core op, no word of a core
op's attributes and no core type holds a `.` (ADR-2026-11-09-1543). So its
words name no dialect, and its dialect set is empty. Every sum is built on
the core, and its words name only dialects of the sum's set.
-/

namespace Koan

/-- A word that holds no `.` names no dialect. -/
theorem wordDialect_eq_none {w : String} (h : '.' ∉ w.toList) : wordDialect w = none := by
  simp [wordDialect, h]

namespace Core

/-- The core dialect's set is empty: its words are bare. -/
instance instDialectSet : DialectSet CoreDialect := ⟨[]⟩

/-- Every dialect's name is new to the core, whose set is empty: any
dialect can be added to the core. -/
theorem name_new (e : Dialect) [DialectName e] : name e ∉ names CoreDialect :=
  List.not_mem_nil

/-- The name of a core op names no dialect. -/
theorem opName_bare (o : Op) : wordDialect (opName (d := CoreDialect) o) = none := by
  apply wordDialect_eq_none
  cases o <;> first
    | (simp only [opName, Op.name]; decide)
    | (rename_i o _ _ _; cases o <;> simp only [opName, Op.name, FBin.name, FUnary.name] <;> decide)
    | (rename_i k _ _ _; cases k <;> simp only [opName, Op.name, CopyKind.name] <;> decide)

/-- The dialects that attributes name, of two lists one after the other. -/
theorem Attr.dialectsAll_append (as bs : List Attr) :
    Attr.dialectsAll (as ++ bs) = Attr.dialectsAll as ++ Attr.dialectsAll bs := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [Koan.Attr.dialectsAll, ih]

/-- No core type names a dialect. -/
theorem tyAttr_bare (t : Ty) : (tyAttr (d := CoreDialect) t).dialects = [] := by
  cases t with
  | int w =>
    simp only [tyAttr, Ty.attr, Attr.dialects, Option.toList_eq_nil_iff]
    apply wordDialect_eq_none
    intro h
    simp only [String.toList_append, List.mem_append] at h
    rcases h with h | h
    · exact absurd h (by decide)
    · simp only [toString, Nat.repr, String.toList_ofList] at h
      exact absurd (Nat.isDigit_of_mem_toDigits (by decide) (by decide) h) (by decide)
  | float e m =>
    cases hn : floatAlias e m with
    | some n =>
      simp only [tyAttr, Ty.attr, hn]
      unfold floatAlias at hn
      split at hn <;> cases hn <;> decide
    | none => simp [tyAttr, Ty.attr, hn, Attr.dialects, Attr.dialectsAll, wordDialect]
  | ptr n => cases n <;> simp [tyAttr, Ty.attr, Attr.dialects, Attr.dialectsAll, wordDialect]

/-- A list of attributes, each of which names no dialect, names none. -/
theorem attrsMap_bare {α : Type} (f : α → Attr) (h : ∀ a, (f a).dialects = []) :
    ∀ (as : List α), Attr.dialectsAll (as.map f) = []
  | [] => rfl
  | a :: as => by simp [Attr.dialectsAll, h, attrsMap_bare f h as]

/-- The memories that an assembly effect names are integers, and name no
dialect. -/
theorem asmMemories_bare (ms : MemSet AsmMemory) :
    Attr.dialectsAll (AsmEffect.memoryArgs ms) = [] := by
  cases ms with
  | every => rfl
  | these ms => exact attrsMap_bare (fun m : AsmMemory => .int (.ofNat m.val)) (fun _ => rfl) ms

/-- An assembly effect's attribute names no dialect. -/
theorem asmEffect_bare (e : AsmEffect) : e.attr.dialects = [] := by
  cases e <;> simp [AsmEffect.attr, Attr.dialects, asmMemories_bare, wordDialect]

/-- The attribute of an assembly block's effects names no dialect. -/
theorem asmEffects_bare (es : AsmEffects) : es.attr.dialects = [] := by
  cases es with
  | all => rfl
  | explicit terms => simp [AsmEffects.attr, Attr.dialects, attrsMap_bare _ asmEffect_bare, wordDialect]

/-- No word of a core op's attributes names a dialect. -/
theorem opAttrs_bare (o : Op) : Attr.dialectsAll (opAttrs (d := CoreDialect) o) = [] := by
  have hp (p : Pred) : wordDialect p.name = none := by
    apply wordDialect_eq_none
    cases p <;> decide
  have hw (f : WrapFlags) : Attr.dialectsAll f.attrs = [] := by
    rcases f with ⟨_ | _, _ | _⟩ <;>
      simp [WrapFlags.attrs, Attr.dialectsAll, Attr.dialects, wordDialect]
  have hf (fl : FastMath) : Attr.dialectsAll fl.attrs = [] := by
    rcases fl with ⟨_ | _, _ | _, _ | _, _ | _, _ | _⟩ <;>
      simp [FastMath.attrs, Attr.dialectsAll, Attr.dialects, wordDialect]
  have hr (r : RoundingMode) : (roundAttr r).dialects = [] := by
    cases r <;> simp [roundAttr, RoundingMode.word, Attr.dialectsAll, Attr.dialects, wordDialect]
  cases o with
  | const w v =>
    simp only [opAttrs, Op.attrs, Attr.dialectsAll, List.append_nil]
    unfold constAttr
    split
    · split <;> simp [Attr.dialects, wordDialect]
    · simp [Attr.dialects]
  | icmp p w => simp [opAttrs, Op.attrs, Attr.dialectsAll, Attr.dialects, hp]
  | fconst => simp [opAttrs, Op.attrs, Attr.dialectsAll, Attr.dialects]
  | fcmp p fl =>
    have hq : wordDialect p.name = none := by
      apply wordDialect_eq_none
      cases p <;> decide
    simp [opAttrs, Op.attrs, Attr.dialectsAll_append, hf fl, Attr.dialectsAll, Attr.dialects, hq]
  | fbin o fl =>
    cases o <;> simp [opAttrs, Op.attrs, Attr.dialectsAll_append, hf fl, FBin.attrs, hr,
      Attr.dialectsAll]
  | fma fl r => simp [opAttrs, Op.attrs, Attr.dialectsAll_append, hf fl, hr, Attr.dialectsAll]
  | sitofp r | uitofp r | fptrunc r => simp [opAttrs, Op.attrs, hr, Attr.dialectsAll]
  | funary o fl =>
    cases o <;> simp [opAttrs, Op.attrs, Attr.dialectsAll_append, hf fl, FUnary.attrs, hr,
      Attr.dialectsAll]
  | add _ f | sub _ f | mul _ f => exact hw f
  | sdiv _ e | udiv _ e =>
    cases e <;> simp [opAttrs, Op.attrs, Attr.dialectsAll, Attr.dialects, wordDialect]
  | callIndirect ts rs =>
    have bare (xs : List Ty) : Attr.dialectsAll (xs.map Ty.attr) = [] := by
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        have hx := tyAttr_bare x
        simp only [tyAttr] at hx
        simp [Attr.dialectsAll, hx, ih]
    simp [opAttrs, Op.attrs, indirectCallAttrs, Attr.dialectsAll, Attr.dialects, wordDialect, bare]
  | call _ _ _ bv =>
    have bare : Attr.dialectsAll (bv.map byvalSiteAttr) = [] := by
      induction bv with
      | nil => rfl
      | cons m bv ih => simp [Attr.dialectsAll, Attr.dialects, byvalSiteAttr, wordDialect, ih]
    simp [opAttrs, Op.attrs, Attr.dialectsAll, Attr.dialects, bare]
  | tailCall => simp [opAttrs, Op.attrs, Attr.dialectsAll, Attr.dialects]
  | tailCallIndirect ts =>
    have bare (xs : List Ty) : Attr.dialectsAll (xs.map Ty.attr) = [] := by
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        have hx := tyAttr_bare x
        simp only [tyAttr] at hx
        simp [Attr.dialectsAll, hx, ih]
    simp [opAttrs, Op.attrs, tailCallAttrs, Attr.dialectsAll, Attr.dialects, wordDialect, bare]
  | asmBlock b _ _ =>
    simp [opAttrs, Op.attrs, AsmBlock.attrs, Attr.dialectsAll, Attr.dialects, wordDialect,
      attrsMap_bare Attr.str (fun _ => rfl), asmEffects_bare]
  | alloca k t c a =>
    have hk : '.' ∉ k.word.toList := by cases k <;> decide
    have ht := tyAttr_bare t
    simp only [tyAttr] at ht
    by_cases hc : c = 1 <;> cases a <;>
      simp [opAttrs, Op.attrs, allocaAttrs, hc, Attr.dialectsAll, Attr.dialects, hk, ht,
        wordDialect]
  | load o _ a | store o _ a | loadPtr o _ a | storePtr o _ a | loadFloat o _ _ a
  | storeFloat o _ _ a =>
    have ho : '.' ∉ o.word.toList := by cases o <;> decide
    cases a <;> simp [opAttrs, Op.attrs, loadAttrs, Attr.dialectsAll, Attr.dialects, ho, wordDialect]
  | volatileLoad o _ a | volatileStore o _ a =>
    have ho : '.' ∉ o.word.toList := by cases o <;> decide
    cases a <;> simp [opAttrs, Op.attrs, volatileAttrs, Attr.dialectsAll, Attr.dialects, ho, wordDialect]
  | memCopy _ o | memSet o =>
    have ho : '.' ∉ o.word.toList := by cases o <;> decide
    simp [opAttrs, Op.attrs, loadAttrs, Attr.dialectsAll, Attr.dialects, ho, wordDialect]
  | _ => rfl

/-- The core dialect's words name no dialect. -/
theorem lawfulDialectSet : LawfulDialectSet CoreDialect where
  opName_mem o x h := by simp [opName_bare o] at h
  opAttrs_mem o x h := by simp [opAttrs_bare o] at h
  tyAttr_mem t _ x h := by simp [tyAttr_bare t] at h
  kind_mem _ h := nomatch h

instance instLawfulDialectSet : LawfulDialectSet CoreDialect := lawfulDialectSet

end Core

end Koan
