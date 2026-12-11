import Koan.Core.MemRules
import Koan.Core.Unlawful
import Koan.Execution.EffectLaws

/-!
# Core effects in the set monad

Arithmetic and control operations implement their value and exit rules
without consulting memory. The core's full effect inventory uses these
lemmas for operations that lift to the memory interpreter.
-/

namespace Koan.Core

/-! # No may-UB -/

/-- Every core op that does not declare may-UB never ends in UB: each rule
gives its result, or its exit, at once. -/
theorem Op.neverUB_all : (op : Op) → (Koan.effects (d := CoreDialect) op).mayUB = false →
    NeverUBSetM (d := CoreDialect) op
  | .const .., _ | .fconst .., _ | .poison _, _ =>
    fun _ _ => ⟨fun _ h => (by cases h), fun h => nomatch h⟩
  | .add .., _ | .sub .., _ | .mul .., _ | .and _, _ | .or _, _ | .xor _, _ | .shl _, _
  | .lshr _, _ | .ashr _, _ | .icmp .., _ | .fcmp .., _ => fun
    | .cons _ (.cons _ .nil), _ => ⟨fun _ h => (by cases h), fun h => nomatch h⟩
  | .select _, _ => fun
    | .cons _ (.cons _ (.cons _ .nil)), _ => ⟨fun _ h => (by cases h), fun h => nomatch h⟩
  | .zext .., _ | .sext .., _ | .trunc .., _ => fun
    | .cons _ .nil, _ => ⟨fun _ h => (by cases h), fun h => nomatch h⟩
  | .toBits .., _ | .ofBits .., _ | .fptosi .., _ | .fptoui .., _ => fun
    | .cons _ .nil, _ => ⟨fun _ h => (by cases h), fun h => nomatch h⟩
  | .freeze w, _ => fun
    | .cons a .nil, _ => ⟨fun _ h => (by
        obtain ⟨_, h, _⟩ := (freeze_denote w a _).1 h
        cases h), fun h => nomatch h⟩
  | .br, _ | .ret _, _ => fun _ _ => ⟨fun h => (nomatch h), fun _ h => (by cases h)⟩
  | .tailCall .., _ => fun _ _ => ⟨fun h => (nomatch h), fun _ h => h⟩
  | .call .., _ | .alloca .., _ | .fieldAddr .., _ | .globalAddr .., _ | .funcAddr .., _
  | .ptrFromInt .., _ | .asmBlock .., _ =>
    fun _ _ => ⟨fun _ h => h, fun h => nomatch h⟩
  | .fbin o fl e m, _ => fbin_neverUB o fl e m
  | .funary o fl e m, _ => funary_neverUB o fl e m
  | .fma fl r e m, _ => fma_neverUB fl r e m
  | .sitofp r n e m, _ => intToFloat_neverUB r n e m true
  | .uitofp r n e m, _ => intToFloat_neverUB r n e m false
  | .fpext e m e' m', _ => convertFloat_neverUB e m e' m' none
  | .fptrunc r e m e' m', _ => convertFloat_neverUB e m e' m' (some r)
  | .ptradd n w, _ => ptradd_neverUB n w
  | .sdiv .., h | .udiv .., h | .srem _, h | .urem _, h | .condBr, h
  | .unreachable, h | .load .., h | .store .., h | .loadPtr .., h | .storePtr .., h
  | .loadFloat .., h | .storeFloat .., h | .memCopy .., h | .memSet .., h | .ptrExpose .., h =>
    nomatch h

/-! # No may produce poison -/

/-- An operand vector of one value with no poison holds a defined value. -/
theorem defined₁ {a : PoisonOr (BitVec w)}
    (h : ¬ (HVector.cons (f := toType) (as := []) (a := i w) a .nil).Any TyPoison.IsPoison) :
    ∃ x, a = .value x := by
  cases a with
  | poison => exact absurd (.inl rfl) h
  | value x => exact ⟨x, rfl⟩

/-- An operand vector of two values with no poison holds defined values. -/
theorem defined₂ {a : PoisonOr (BitVec w)} {b : PoisonOr (BitVec w')}
    (h : ¬ (HVector.cons (f := toType) (a := i w) a (.cons (a := i w') b .nil)).Any
      TyPoison.IsPoison) :
    ∃ x y, a = .value x ∧ b = .value y := by
  cases a with
  | poison => exact absurd (.inl rfl) h
  | value x =>
    cases b with
    | poison => exact absurd (.inr (.inl rfl)) h
    | value y => exact ⟨x, y, rfl, rfl⟩

/-- An operand vector of two floats with no poison holds defined values. -/
theorem defined₂Float {a b : PoisonOr (BitVec (floatWidth e m))}
    (h : ¬ (HVector.cons (f := toType) (a := Ty.float e m) a
      (.cons (a := Ty.float e m) b .nil)).Any TyPoison.IsPoison) :
    ∃ x y, a = .value x ∧ b = .value y := by
  cases a with
  | poison => exact absurd (.inl rfl) h
  | value x =>
    cases b with
    | poison => exact absurd (.inr (.inl rfl)) h
    | value y => exact ⟨x, y, rfl, rfl⟩

/-- A vector of one value that is not poison holds no poison. -/
theorem not_any_of_ne {v : PoisonOr (BitVec w)} (h : v ≠ .poison) :
    ¬ (HVector.cons (f := toType) (as := []) (a := i w) v .nil).Any TyPoison.IsPoison
  | .inl h' => h h'

/-- A vector of one float that is not poison holds no poison. -/
theorem not_any_of_ne_float {v : PoisonOr (BitVec (floatWidth e m))} (h : v ≠ .poison) :
    ¬ (HVector.cons (f := toType) (as := []) (a := Ty.float e m) v .nil).Any TyPoison.IsPoison
  | .inl h' => h h'

/-- On defined operands, the rule of a division whose quotient is defined
gives a defined result when it gives one. -/
theorem ruleOfEv_divEv_defined {q : BitVec w → BitVec w → PoisonOr (BitVec w)}
    (hq : ∀ x y, ∃ z, q x y = .value z) (x y : BitVec w) (rs : HVector toType [i w])
    (h : ruleOfEv (m := SetM) (divEv name signed q) (.cons (.value x) (.cons (.value y) .nil))
      (.ok rs)) : ¬ rs.Any TyPoison.IsPoison := by
  rcases (ruleOfEv_iff _ _ _ _).1 h with ⟨v, hv, he⟩ | ⟨_, _, he⟩
  · cases he
    rw [divEv.eq_3] at hv
    split at hv
    · cases hv
    · split at hv
      · cases hv
      · cases hv
        obtain ⟨z, hz⟩ := hq x y
        rw [hz]
        exact not_any_of_ne fun h => nomatch h
  · cases he

/-- A flag of `add`, `sub` or `mul` is the one way they may produce
poison: an instance that does not declare it has no flags. -/
theorem flags_none {f : WrapFlags} (h : (f != {}) = false) : f = {} := by
  simpa using h

/-- Every core op that does not declare that it may produce poison makes
none: on operands with no poison, it gives a defined result. -/
theorem Op.makesNoPoison_all : (op : Op) → (Koan.effects (d := CoreDialect) op).mayPoison = false →
    MakesNoPoisonSetM (d := CoreDialect) op
  | .const _ v, _ => fun _ _ _ _ h => by cases h; exact not_any_of_ne fun h => nomatch h
  | .fconst .., _ => fun _ _ _ _ h => by cases h; exact not_any_of_ne_float fun h => nomatch h
  | .fcmp _ fl .., h => fun _ args hd _ hr => match args, hd, hr with
    | .cons _ (.cons _ .nil), hd, hr => by
      obtain ⟨x, y, rfl, rfl⟩ := defined₂Float hd
      cases hr
      refine not_any_of_ne ?_
      simp only [fcmpValues, operandsBreak_eq_false h]
      exact fun h => nomatch h
  | .add _ f, h | .sub _ f, h | .mul _ f, h => by
    obtain rfl := flags_none h
    exact fun _ args hd _ hr => match args, hd, hr with
      | .cons _ (.cons _ .nil), hd, hr => by
        obtain ⟨x, y, rfl, rfl⟩ := defined₂ hd
        cases hr
        exact not_any_of_ne fun h => nomatch h
  | .and _, _ | .or _, _ | .xor _, _ | .icmp .., _ => fun _ args hd _ hr => match args, hd, hr with
    | .cons _ (.cons _ .nil), hd, hr => by
      obtain ⟨x, y, rfl, rfl⟩ := defined₂ hd
      cases hr
      exact not_any_of_ne fun h => nomatch h
  | .sdiv _ x, h | .udiv _ x, h => by
    cases (show x = false from h)
    exact fun _ args hd rs hr => match args, hd, hr with
      | .cons _ (.cons _ .nil), hd, hr => by
        obtain ⟨x, y, rfl, rfl⟩ := defined₂ hd
        exact ruleOfEv_divEv_defined (fun _ _ => ⟨_, ite_eq_right (by simp)⟩) x y rs hr
  | .srem _, _ | .urem _, _ => fun _ args hd rs hr => match args, hd, hr with
    | .cons _ (.cons _ .nil), hd, hr => by
      obtain ⟨x, y, rfl, rfl⟩ := defined₂ hd
      exact ruleOfEv_divEv_defined (fun _ _ => ⟨_, rfl⟩) x y rs hr
  | .select _, _ => fun _ args hd _ hr => match args, hd, hr with
    | .cons c (.cons a (.cons b .nil)), hd, hr => by
      cases c with
      | poison => exact absurd (.inl rfl) hd
      | value c =>
        obtain ⟨x, y, rfl, rfl⟩ := defined₂ fun h => hd (.inr h)
        cases hr
        refine not_any_of_ne ?_
        simp only [selectValues]
        split <;> simp
  | .zext .., _ | .sext .., _ | .trunc .., _ => fun _ args hd _ hr => match args, hd, hr with
    | .cons _ .nil, hd, hr => by
      obtain ⟨x, rfl⟩ := defined₁ hd
      cases hr
      exact not_any_of_ne fun h => nomatch h
  | .toBits .., _ => fun _ args hd _ hr => match args, hd, hr with
    | .cons a .nil, hd, hr => by
      cases a with
      | poison => exact absurd (.inl rfl) hd
      | value x =>
        cases hr
        exact not_any_of_ne fun h => nomatch h
  | .ofBits .., _ => fun _ args hd _ hr => match args, hd, hr with
    | .cons _ .nil, hd, hr => by
      obtain ⟨x, rfl⟩ := defined₁ hd
      cases hr
      exact not_any_of_ne_float fun h => nomatch h
  | .freeze w, _ => fun _ args _ _ hr => match args, hr with
    | .cons a .nil, hr => by
      obtain ⟨b, he, _⟩ := (freeze_denote w a _).1 hr
      cases he
      exact not_any_of_ne fun h => nomatch h
  | .volatileStore .., _ => fun _ _ _ _ hr => nomatch hr
  | .call .., _ | .callIndirect .., _ | .alloca .., _ | .store .., _ | .storePtr .., _ | .storeFloat .., _
  | .tailCall .., _ | .tailCallIndirect _, _
  | .memCopy .., _ | .memSet .., _ | .fieldAddr .., _ | .globalAddr .., _ | .funcAddr .., _
  | .ptrExpose .., _ | .ptrFromInt .., _ | .asmBlock .., _ =>
    fun _ _ _ _ hr => hr.elim
  | .fbin o fl e m, h => fbin_makesNoPoison o fl e m h
  | .funary o fl e m, h => funary_makesNoPoison o fl e m h
  | .fma fl r e m, h => fma_makesNoPoison fl r e m h
  | .sitofp r n e m, _ => intToFloat_makesNoPoison r n e m true
  | .uitofp r n e m, _ => intToFloat_makesNoPoison r n e m false
  | .fpext e m e' m', _ => convertFloat_makesNoPoison e m e' m' none
  | .fptrunc r e m e' m', _ => convertFloat_makesNoPoison e m e' m' (some r)
  | .ptradd n w, _ => ptradd_makesNoPoison n w
  | .br, _ | .condBr, _ | .ret _, _ | .unreachable, _ => fun h => nomatch h
  | .load .., h | .poison _, h | .shl _, h | .lshr _, h | .ashr _, h | .fptosi .., h | .fptoui .., h => nomatch h

/-! # No control -/

/-- Every core op that does not declare control is not a terminator. -/
theorem Op.notControl_all (op : Op) (h : (Koan.effects (d := CoreDialect) op).control = false) :
    Koan.isTerminator (d := CoreDialect) op = false := by
  cases op <;> first | rfl | exact nomatch h

end Koan.Core
