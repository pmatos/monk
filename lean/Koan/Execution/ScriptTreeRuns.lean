import Koan.Execution.ScriptTree
import Koan.Execution.CallRelation

/-!
# Scripted paths through a function

Rules for the operations and declaration calls lift to entire runs,
including the frames of ordinary callees. The executable rules and the
traced rules may use different monads.
-/

namespace Koan.Script.Sound

variable {A σ W ε α β κ : Type} {fits : W → A → Prop}

abbrev ExceptPath (fits : W → A → Prop) (x : ExceptT κ (M A σ W ε) α) (y : ExceptT κ (TraceM A σ) α) := Sound fits x.run y.run

theorem pureExcept (a : α) :
    ExceptPath (A := A) (σ := σ) (W := W) (ε := ε) (κ := κ) fits (pure a) (pure a) := pureVal _

theorem check (e : Except κ α) :
    ExceptPath (A := A) (σ := σ) (W := W) (ε := ε) (κ := κ) fits (liftExcept e) (liftExcept e) := by
  cases e <;> exact pureVal _

theorem liftExceptT {x : M A σ W ε α} {y : TraceM A σ α} (h : Sound fits x y) :
    ExceptPath (κ := κ) fits (ExceptT.lift x) (ExceptT.lift y) := by
  change Sound fits (Except.ok <$> x) (Except.ok <$> y)
  rw [map_eq_pure_bind, map_eq_pure_bind]
  exact bind h fun _ => pureVal _

theorem bindExcept {x : ExceptT κ (M A σ W ε) α} {y : ExceptT κ (TraceM A σ) α}
    (h : ExceptPath fits x y) {f : α → ExceptT κ (M A σ W ε) β} {g : α → ExceptT κ (TraceM A σ) β}
    (k : ∀ a, ExceptPath fits (f a) (g a)) : ExceptPath fits (x >>= f) (y >>= g) := by
  apply h.bind
  intro r
  cases r with
  | ok a => exact k a
  | error er => exact pureVal _

variable {N : Type} [DecidableEq N] {w : N → Nat}
  {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]

variable [sd : DialectDenote d (M A (TraceState N w) W ε)] [td : DialectDenote d (TraceM A (TraceState N w))]
  [sx : DialectExtCall d (M A (TraceState N w) W ε)] [tx : DialectExtCall d (TraceM A (TraceState N w))]

/-- The op and declaration rules on which the bounded function interpreter
relies. An extension showing its own events supplies the same obligations
as the base, including its access faults. -/
structure OpRules (fits : W → A → Prop) : Prop where
  denote : ∀ op args, Sound fits (DialectDenote.denote (d := d) (m := M A (TraceState N w) W ε) op args)
    (DialectDenote.denote (m := TraceM A (TraceState N w)) op args)
  exit : ∀ op args, Sound fits (DialectDenote.exit (d := d) (m := M A (TraceState N w) W ε) op args)
    (DialectDenote.exit (m := TraceM A (TraceState N w)) op args)
  pick : ∀ op good args, Sound fits (DialectDenote.pick (d := d) (m := M A (TraceState N w) W ε) op good args)
    (DialectDenote.pick (m := TraceM A (TraceState N w)) op good args)
  hooks : HooksRelated d (m := M A (TraceState N w) W ε) (n := TraceM A (TraceState N w)) (Sound fits)

omit [DecidableEq N] [DecidableEq d.Ty] [DialectCall d] sx tx in
/-- The places of a signature preserve scripted paths when both layers do
the default there. -/
theorem hooks_of_default (hs : HooksDefault d (M A (TraceState N w) W ε))
    (ht : HooksDefault d (TraceM A (TraceState N w))) :
    HooksRelated d (m := M A (TraceState N w) W ε) (n := TraceM A (TraceState N w)) (Sound fits) :=
  HooksRelated.of_default ⟨pureVal, fun h k => bind h k⟩ hs ht

omit [DialectCall d] sx tx in
/-- A call preserves scripted paths when its hooks and its callee's bodies
do. -/
theorem callWith
    (hooks : HooksRelated d (m := M A (TraceState N w) W ε) (n := TraceM A (TraceState N w))
      (Sound fits)) {run : Func d → Env d → List (Operation d) →
      ExceptT Stuck (M A (TraceState N w) W ε) (Result (List (DVal d) × Nat))}
    {run' : Func d → Env d → List (Operation d) →
      ExceptT Stuck (TraceM A (TraceState N w)) (Result (List (DVal d) × Nat))}
    {g : Func d} {args : List (DVal d)} (h : ∀ g env os, ExceptPath fits (run g env os) (run' g env os)) :
    ExceptPath fits (Func.callWith run g args) (Func.callWith run' g args) :=
  Func.callWith_related ⟨pureVal, fun h k => bind h k⟩ hooks (Q := fun x y => ExceptPath fits x y)
    ⟨pureExcept, fun h k => bindExcept h k⟩ check liftExceptT Sound.frame h g args

omit [DecidableEq d.Ty] [DialectCall d] sx tx in
/-- A tail call's hop preserves scripted paths when its hooks and its
callee's bodies do. -/
theorem tailBody
    (hooks : HooksRelated d (m := M A (TraceState N w) W ε) (n := TraceM A (TraceState N w))
      (Sound fits)) {run : Func d → Env d → List (Operation d) →
      ExceptT Stuck (M A (TraceState N w) W ε) (Result (List (DVal d) × Nat))}
    {run' : Func d → Env d → List (Operation d) →
      ExceptT Stuck (TraceM A (TraceState N w)) (Result (List (DVal d) × Nat))}
    {g : Func d} {args : List (DVal d)} {body : List (Operation d)}
    (h : ∀ g env os, ExceptPath fits (run g env os) (run' g env os)) :
    ExceptPath fits (Func.tailBody run g args body) (Func.tailBody run' g args body) :=
  Func.tailBody_related ⟨pureVal, fun h k => bind h k⟩ hooks (Q := fun x y => ExceptPath fits x y)
    ⟨pureExcept, fun h k => bindExcept h k⟩ liftExceptT (fun h => Sound.tail h) h g args body

/-- Atomic declaration semantics and ordinary operation semantics for one world. -/
structure Rules (fits : W → A → Prop) : Prop extends OpRules (d := d) (ε := ε) (w := w) fits where
  external : ∀ g args rs, Sound fits (DialectExtCall.extCall (d := d) (m := M A (TraceState N w) W ε) g args rs)
    (DialectExtCall.extCall (m := TraceM A (TraceState N w)) g args rs)

/-- A scripted path through a function, including its local callees and
frames, has the same result and events in the installed traced semantics. -/
theorem runOps (rules : Rules (d := d) (A := A) (N := N) (W := W) (ε := ε) (w := w) fits) (mod : Module d) (fuel : Nat) :
    ∀ f env os, ExceptPath fits (Func.runOps (m := M A (TraceState N w) W ε) mod fuel f env os)
      (Func.runOps (m := TraceM A (TraceState N w)) mod fuel f env os) := by
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro f env os
    match fuel, os with
    | 0, _ => simp only [Func.runOps]; exact pureExcept _
    | _ + 1, [] => simp only [Func.runOps]; exact check _
    | n + 1, o :: os =>
      simp only [Func.runOps]
      all_goals repeat' first
        | apply pureExcept
        | apply check
        | (apply Sound.callWith rules.hooks; intro _ _ _)
        | (apply Sound.tailBody rules.hooks; intro _ _ _)
        | apply bindExcept; rotate_left; intro _
        | apply liftExceptT
        | apply rules.denote
        | apply rules.exit
        | apply rules.pick
        | apply rules.external
        | exact ih _ (by omega) _ _ _
        | split

/-- Entering a function on its arguments and running its body preserves
scripted paths through to the top-level return, UB or fuel limit. -/
theorem run (rules : Rules (d := d) (A := A) (N := N) (W := W) (ε := ε) (w := w) fits) (mod : Module d) (f : Func d)
    (args : HVector toType (f.params.map (·.2))) (fuel : Nat) :
    ExceptPath fits (f.run (m := M A (TraceState N w) W ε) mod args fuel) (f.run (m := TraceM A (TraceState N w)) mod args fuel) := by
  simp only [Func.run]
  apply bindExcept (Sound.callWith rules.hooks fun g env body => runOps rules mod fuel g env body)
  rintro (⟨vs, k⟩ | _) <;> exact pureExcept _

end Koan.Script.Sound
