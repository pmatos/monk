import KoanRef.Steps

/-!
A run of the spec's interpreter, `Func.runOps`, depends on its environment
only through what the environment gives each name: `runOps_congr` proves
that two environments with the same `List.lookup` (`Same`) give the same
run, with the equations of `KoanRef.Steps`. So `koan-ref` may keep an
environment in any form that gives each name what the spec's list gives it
(`KoanRef.Bindings`). A tail call's callee runs in an environment of its
own, so a tail call does not depend on its caller's.
-/

namespace KoanRef.Machine

open Koan

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  {m : Type → Type} [Monad m] [MonadFrame m] [DialectDenote d m] [interaction : CallInteraction d m]

/-! # A run depends on its environment only through `List.lookup` -/

section Congr

variable (M : Module d)

/-- Runs with `n` steps of fuel do not tell apart environments that give
every name the same value. -/
def RunsSame (n : Nat) : Prop :=
  ∀ (f : Func d) (e₁ e₂ : Env d) (os : List (Operation d)), Same e₁ e₂ →
    Func.runOps (m := m) M n f e₁ os = Func.runOps M n f e₂ os

variable {M} [LawfulMonad m]

theorem afterDenote_congr {n : Nat} (hrun : RunsSame (m := m) M n) (f : Func d) {e₁ e₂ : Env d}
    (h : Same e₁ e₂) (o : Operation d) (os : List (Operation d))
    (rs : HVector toType (returnTypes o.op)) :
    afterDenote (m := m) M n f e₁ o os rs = afterDenote M n f e₂ o os rs := by
  unfold afterDenote
  simp only [bind_eq]
  split
  · rw [liftExcept_ok_bind, liftExcept_ok_bind]
    exact hrun f _ _ os (Same.append _ h)
  · rfl

theorem afterExit_congr {n : Nat} (hrun : RunsSame (m := m) M n) (f : Func d) {e₁ e₂ : Env d}
    (h : Same e₁ e₂) (o : Operation d) (args : HVector toType (sig o.op)) (x : Exit) :
    afterExit (m := m) M n f e₁ o args x = afterExit M n f e₂ o args x := by
  cases x with
  | ret => rfl
  | goto i =>
    dsimp only [afterExit]
    have hj := jump_congr f h o.succs i
    generalize f.jump e₁ o.succs i = r₁ at hj ⊢
    generalize f.jump e₂ o.succs i = r₂ at hj ⊢
    rcases r₁ with e₁' | ⟨b₁, e₁'⟩ <;> rcases r₂ with e₂' | ⟨b₂, e₂'⟩
    · cases hj; rfl
    · exact hj.elim
    · exact hj.elim
    · obtain ⟨rfl, hs⟩ := hj
      rw [liftExcept_ok_bind, liftExcept_ok_bind]
      exact hrun f e₁' e₂' b₁.body hs

theorem afterExt_congr {n : Nat} (hrun : RunsSame (m := m) M n) (f : Func d) {e₁ e₂ : Env d}
    (h : Same e₁ e₂) (o : Operation d) (os : List (Operation d)) (s : Name)
    (vs : List (DVal d)) :
    afterExt (m := m) M n f e₁ o os s vs = afterExt M n f e₂ o os s vs := by
  unfold afterExt
  split
  · simp only [bind_eq]
    split
    · rw [liftExcept_ok_bind, liftExcept_ok_bind]
      exact hrun f _ _ os (Same.append _ h)
    · rfl
  · rfl

theorem afterCall_congr {n : Nat} (hrun : ∀ j ≤ n, RunsSame (m := m) M j) (f : Func d)
    {e₁ e₂ : Env d} (h : Same e₁ e₂) (o : Operation d) (os : List (Operation d)) (s : Name)
    (r : Result (List (DVal d) × Nat)) :
    afterCall (m := m) M n f e₁ o os s r = afterCall M n f e₂ o os s r := by
  cases r with
  | fuelExhausted => rfl
  | ret p =>
    obtain ⟨vs, k⟩ := p
    dsimp only [afterCall]
    split
    · simp only [bind_eq]
      split
      · rw [liftExcept_ok_bind, liftExcept_ok_bind]
        exact hrun _ (Nat.min_le_right k n) f _ _ os (Same.append _ h)
      · rfl
    · rfl

theorem callAt_congr {n : Nat} (hrun : ∀ j ≤ n, RunsSame (m := m) M j) (f : Func d)
    {e₁ e₂ : Env d} (h : Same e₁ e₂) (o : Operation d) (os : List (Operation d)) (s : Name)
    {ts : List d.Ty} (cargs : HVector toType ts) :
    callAt (m := m) M n f e₁ o os s cargs = callAt M n f e₂ o os s cargs := by
  cases interaction with
  | atomic call =>
    letI : CallInteraction d m := .atomic call
    unfold callAt; split
    · congr 1; funext p; obtain ⟨body, genv⟩ := p
      show _ >>= _ = _ >>= _
      congr 1; funext r
      exact afterCall_congr hrun f h o os s r
    · split
      · dsimp only; congr 1; funext vs; exact afterExt_congr (hrun n (Nat.le_refl n)) f h o os s vs
      · rfl
  | interact apply =>
    letI : CallInteraction d m := .interact apply
    unfold callAt; split
    · congr 1; funext p; obtain ⟨body, genv⟩ := p
      show _ >>= _ = _ >>= _
      congr 1; funext r
      exact afterCall_congr hrun f h o os s r
    · split
      · dsimp only
        congr 1; funext r
        cases r with
        | fuelExhausted => rfl
        | ret v => exact afterExt_congr (hrun _ (Nat.min_le_right _ n)) f h o os s v.1
      · rfl

theorem afterPick_congr {n : Nat} (hrun : ∀ j ≤ n, RunsSame (m := m) M j) (f : Func d)
    {e₁ e₂ : Env d} (h : Same e₁ e₂) (o : Operation d) (os : List (Operation d))
    (args : HVector toType (sig o.op)) (s : Name) :
    afterPick (m := m) M n f e₁ o os args s = afterPick M n f e₂ o os args s := by
  match n with
  | 0 => rfl
  | n + 1 =>
    exact callAt_congr (fun j hj => hrun j (Nat.le_succ_of_le hj)) f h o os s args.tail

/-- Two environments that give every name the same value give the same
run. -/
theorem runOps_congr (n : Nat) : RunsSame (m := m) M n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro f e₁ e₂ os h
    match n, os with
    | 0, _ => rw [runOps_zero, runOps_zero]
    | n + 1, [] => rw [runOps_nil, runOps_nil]
    | n + 1, o :: os =>
      have ihn : ∀ j ≤ n, RunsSame (m := m) M j := fun j hj => ih j (Nat.lt_succ_of_le hj)
      by_cases hr : o.ownsCoreRegion = true
      · rw [runOps_region hr, runOps_region hr]
      have hr' := Bool.of_not_eq_true hr
      have hops := operands_congr h (sig o.op) o.operands
      cases ha : e₂.operands (sig o.op) o.operands with
      | error e =>
        rw [runOps_operands hr' (hops.trans ha), runOps_operands hr' ha]
      | ok args =>
        have ha₁ := hops.trans ha
        cases hT : isTerminator o.op with
        | true =>
          cases hos : (!os.isEmpty) with
          | true => rw [runOps_follows hr' ha₁ hT hos, runOps_follows hr' ha hT hos]
          | false =>
            cases hc : callee? o.op with
            | none =>
              rw [runOps_exit hr' ha₁ hT hos hc, runOps_exit hr' ha hT hos hc]
              congr 1
              funext x
              exact afterExit_congr (ihn n (Nat.le_refl n)) f h o args x
            | some c =>
              cases c with
              | fixed s => rw [runOps_tail hr' ha₁ hT hos hc, runOps_tail hr' ha hT hos hc]
              | picked => rw [runOps_tailPick hr' ha₁ hT hos hc, runOps_tailPick hr' ha hT hos hc]
        | false =>
          cases hc : callee? o.op with
          | none =>
            rw [runOps_denote hr' ha₁ hT hc, runOps_denote hr' ha hT hc]
            congr 1
            funext rs
            exact afterDenote_congr (ihn n (Nat.le_refl n)) f h o os rs
          | some c =>
            cases c with
            | fixed s =>
              rw [runOps_fixed hr' ha₁ hT hc, runOps_fixed hr' ha hT hc]
              exact callAt_congr ihn f h o os s args
            | picked =>
              rw [runOps_pick hr' ha₁ hT hc, runOps_pick hr' ha hT hc]
              congr 1
              funext s
              exact afterPick_congr ihn f h o os args s

end Congr

end KoanRef.Machine
