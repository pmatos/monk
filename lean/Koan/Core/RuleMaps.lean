import Koan.Core.IndirectCallLaws
import Koan.Core.FloatArithLaws
import Koan.Core.FloatOfIntLaws
import Koan.Core.FloatConvertLaws
import Koan.Core.Lawful

/-!
# The core's rules in another monad

The core's rules are written once, for any monad with the effects they ask
for (the section on the core dialect's semantics). A monad morphism that
keeps choice and UB maps each rule in one monad to the same rule in the
other: `freeze`'s choice to a choice, a division's UB to UB, a result to
the same result. So the core's semantics in one monad maps to its
semantics in the other, op by op, wherever the two give an op with no rule
the same image.
-/

namespace Koan.Core

section

variable {μ ν : Type → Type} [Monad μ] [Monad ν] [MonadChoice μ] [MonadChoice ν] [MonadUB μ]
  [MonadUB ν] (φ : MonadMorphism μ ν) (hk : φ.KeepsChoiceUB)
include hk

/-- A morphism that keeps choice and UB maps `freeze`'s rule in `μ` to its
rule in `ν`. -/
theorem freezeValue_map {w : Nat} (a : PoisonOr (BitVec w)) :
    φ.map (freezeValue (m := μ) a) = freezeValue a := by
  cases a with
  | value _ => exact φ.map_pure _
  | poison => exact φ.map_bind_pure (hk.choose w) _

/-- Such a morphism maps a rule made by `ruleOfEv`, such as a division's, in
`μ` to the same rule in `ν`. -/
theorem ruleOfEv_map {w : Nat}
    (g : PoisonOr (BitVec w) → PoisonOr (BitVec w) → Ev (PoisonOr (BitVec w)))
    (args : HVector toType [i w, i w]) : φ.map (ruleOfEv (m := μ) g args) = ruleOfEv g args := by
  match args with
  | .cons a (.cons b .nil) =>
    simp only [ruleOfEv]
    cases g a b
    · exact φ.map_pure _
    · exact hk.ub _

/-- Such a morphism maps a terminator's rule made by `exitOfEv`, such as
`cond_br`'s, in `μ` to the same rule in `ν`. -/
theorem exitOfEv_map (e : Ev Exit) : φ.map (exitOfEv (m := μ) e) = exitOfEv e := by
  cases e
  · exact φ.map_pure _
  · exact hk.ub _

/-- A morphism that keeps choice and UB maps the core's semantics in `μ` to
its semantics in `ν`, op by op, when it maps what an op with no rule does
in `μ` to what it does in `ν`. -/
theorem denoteIn_mapsDenote (zm : {α : Type} → Op → μ α) (zn : {α : Type} → Op → ν α)
    (hz : ∀ {α : Type} (op : Op), φ.map (zm op : μ α) = zn op) :
    letI := denoteIn @zm
    letI := denoteIn @zn
    φ.MapsDenote (d := CoreDialect) :=
  letI := denoteIn @zm
  letI := denoteIn @zn
  { denote := fun
      | .add _ _, .cons _ (.cons _ .nil) | .sub _ _, .cons _ (.cons _ .nil)
      | .mul _ _, .cons _ (.cons _ .nil) | .and _, .cons _ (.cons _ .nil)
      | .or _, .cons _ (.cons _ .nil) | .xor _, .cons _ (.cons _ .nil)
      | .shl _, .cons _ (.cons _ .nil) | .lshr _, .cons _ (.cons _ .nil)
      | .ashr _, .cons _ (.cons _ .nil) | .zext .., .cons _ .nil | .sext .., .cons _ .nil
      | .trunc .., .cons _ .nil | .toBits .., .cons _ .nil | .ofBits .., .cons _ .nil
      | .fptosi .., .cons _ .nil | .fptoui .., .cons _ .nil
      | .icmp .., .cons _ (.cons _ .nil)
      | .fcmp .., .cons _ (.cons _ .nil) | .select _, .cons _ (.cons _ (.cons _ .nil))
      | .ptradd .., .cons _ (.cons _ .nil) | .const .., _ | .fconst .., _ | .poison _, _ =>
        φ.map_pure _
      | .volatileLoad .., _ | .volatileStore .., _ => hk.ub _
      | .freeze _, .cons a .nil => φ.map_bind_pure (freezeValue_map φ hk a) _
      | .fbin o fl _ _, .cons a (.cons b .nil) => φ.map_bind_pure (fbinValues_map φ hk o fl a b) _
      | .funary o fl _ _, .cons a .nil => φ.map_bind_pure (funaryValue_map φ hk o fl a) _
      | .fma fl _ _ _, .cons a (.cons b (.cons c .nil)) =>
        φ.map_bind_pure (fmaValues_map φ hk fl a b c) _
      | .sitofp _ _ e m, .cons a .nil => φ.map_bind_pure (intToFloat_map φ hk e m true a) _
      | .uitofp _ _ e m, .cons a .nil => φ.map_bind_pure (intToFloat_map φ hk e m false a) _
      | .fpext e m e' m', .cons a .nil | .fptrunc _ e m e' m', .cons a .nil =>
        φ.map_bind_pure (convertFloat_map φ hk e m e' m' a) _
      | .sdiv _ x, args => ruleOfEv_map φ hk (sdivWith x) args
      | .udiv _ x, args => ruleOfEv_map φ hk (udivWith x) args
      | .srem _, args => ruleOfEv_map φ hk sremValues args
      | .urem _, args => ruleOfEv_map φ hk uremValues args
      | .br, _ | .condBr, _ | .ret _, _ | .unreachable, _ | .callIndirect .., _ | .call .., _ | .alloca .., _
      | .tailCall .., _ | .tailCallIndirect _, _
      | .load .., _ | .store .., _ | .loadPtr .., _ | .storePtr .., _ | .loadFloat .., _
      | .storeFloat .., _ | .memCopy .., _ | .memSet .., _ | .fieldAddr .., _
      | .ptrExpose .., _ | .ptrFromInt .., _ | .globalAddr .., _
      | .funcAddr .., _ | .asmBlock .., _ => hz _
    exit := fun
      | .br, _ | .ret _, _ => φ.map_pure _
      | .condBr, .cons c .nil => exitOfEv_map φ hk (condBrExit c)
      | .unreachable, _ => exitOfEv_map φ hk unreachableExit
      | .const .., _ | .add .., _ | .sub .., _ | .mul .., _ | .sdiv .., _ | .udiv .., _
      | .srem _, _ | .urem _, _ | .and _, _ | .or _, _ | .xor _, _ | .shl _, _ | .lshr _, _
      | .ashr _, _ | .icmp .., _ | .select _, _ | .zext .., _ | .sext .., _ | .trunc .., _
      | .freeze _, _ | .poison _, _ | .callIndirect .., _ | .call .., _ | .fconst .., _
      | .tailCall .., _ | .tailCallIndirect _, _
      | .fcmp .., _ | .fbin .., _ | .funary .., _ | .fma .., _ | .toBits .., _ | .ofBits .., _
      | .sitofp .., _ | .uitofp .., _ | .fpext .., _ | .fptrunc .., _
      | .volatileLoad .., _ | .volatileStore .., _
      | .ptradd .., _ | .alloca .., _ | .load .., _ | .store .., _ | .loadPtr .., _
      | .storePtr .., _ | .loadFloat .., _ | .storeFloat .., _ | .fptosi .., _
      | .fptoui .., _ | .memCopy .., _ | .memSet .., _ | .fieldAddr .., _
      | .ptrExpose .., _ | .ptrFromInt .., _ | .globalAddr .., _
      | .funcAddr .., _ | .asmBlock .., _ => hz _
    pick := pickIn_map φ hk .empty @zm @zn @hz
    resultSlot := fun _ _ => φ.map_pure _
    enterArg := fun _ _ _ => φ.map_pure _
    leaveResult := fun _ _ _ _ => φ.map_pure _ }

end

end Koan.Core
