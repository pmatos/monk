import Koan.Execution.ExternalCallPlaces
import Koan.Execution.Interpreter

/-!
# Running the interpreter in another monad

The interpreter is written once, for any monad. Its meaning is the run in
the set monad, but `koan-ref` cannot compute a set: it runs the interpreter
in a monad whose computations it can walk (ADR-2026-10-29-2017). This
section ties the two. A _monad morphism_ maps the computations of one monad
to those of another, and keeps the steps that runs are built from: ending
at once with a value, running one computation then another, and applying
a function to a result. When it maps each op's computation in the first
monad to the op's computation in the second, the external-call rule in the
first to the rule in the second, and each call's frame to a frame, it maps
the interpreter's run in the first to its run in the
second. The interpreter is written against
an abstract monad, so it cannot tell the two apart: this is the last
theorem below.

`koan-ref`'s exhaustive, scripted and sampled modes rely on it: they run
the interpreter in the tree of choices of the next section, and the morphism
from that tree to the set monad carries their results to the spec's run.

A morphism that also keeps choice and UB maps each op rule written once for
any monad with those effects to the same rule in the other monad, so a
dialect whose rules are written that way meets the theorem's condition op
by op. The condition covers the rule that picks a callee (#48) as it covers
an op's meaning and a terminator's exit.
-/

namespace Koan

/-- A monad morphism from `m` to `n`: it maps each computation of `m` to one
of `n`, and keeps `pure`, `bind` and `map`. -/
structure MonadMorphism (m n : Type → Type) [Monad m] [Monad n] where
  /-- The computation of `n` that a computation of `m` maps to. -/
  map : {α : Type} → m α → n α
  map_pure : ∀ {α : Type} (a : α), map (pure a) = pure a
  map_bind : ∀ {α β : Type} (x : m α) (f : α → m β), map (x >>= f) = map x >>= fun a => map (f a)
  map_map : ∀ {α β : Type} (g : α → β) (x : m α), map (g <$> x) = g <$> map x

variable {m n : Type → Type} [Monad m] [Monad n] (φ : MonadMorphism m n)

/-- A monad morphism from `m` to `n` is one from `ExceptT ε m` to
`ExceptT ε n`, which keeps the error each path may end with. -/
def MonadMorphism.except (ε : Type) : MonadMorphism (ExceptT ε m) (ExceptT ε n) where
  map x := ExceptT.mk (φ.map x.run)
  map_pure a := by
    simp only [pure, ExceptT.pure, ExceptT.run, ExceptT.mk, φ.map_pure]
  map_bind x f := by
    simp only [bind, ExceptT.bind, ExceptT.run, ExceptT.mk, φ.map_bind]
    congr 1
    funext r
    cases r <;> simp [ExceptT.bindCont, φ.map_pure]
  map_map g x := by
    simp only [Functor.map, ExceptT.map, ExceptT.run, ExceptT.mk, φ.map_bind]
    congr 1
    funext r
    cases r <;> simp [φ.map_pure]

/-- A path that ends with an error, or goes on, ends so in both monads. -/
theorem MonadMorphism.except_liftExcept {ε α : Type} (e : Except ε α) :
    (φ.except ε).map (liftExcept e) = liftExcept e := by
  cases e <;> simp [MonadMorphism.except, liftExcept, ExceptT.run, throw, throwThe,
    MonadExceptOf.throw, ExceptT.mk, pure, ExceptT.pure, φ.map_pure]

/-- A computation of `m`, lifted to `ExceptT ε m`, maps to its image,
lifted. -/
theorem MonadMorphism.except_lift {ε α : Type} (x : m α) :
    (φ.except ε).map (ExceptT.lift x) = ExceptT.lift (φ.map x) := by
  simp only [MonadMorphism.except, ExceptT.lift, ExceptT.run, ExceptT.mk, φ.map_map]

/-- The morphism maps a computation that ends with a function of the result
of another as it maps the other. -/
theorem MonadMorphism.map_bind_pure {α β : Type} {x : m α} {y : n α} (h : φ.map x = y)
    (g : α → β) : φ.map (x >>= fun a => pure (g a)) = y >>= fun a => pure (g a) := by
  rw [φ.map_bind, h]
  simp only [φ.map_pure]

/-- The morphism keeps choice and UB: it maps a choice of `w` bits to a
choice of `w` bits, a choice of a NaN to a choice of a NaN, and UB to UB for the same reason. A rule written once
for any monad with these two effects then means in `n` what its image of
the rule in `m` means. -/
structure MonadMorphism.KeepsChoiceUB [MonadChoice m] [MonadChoice n] [MonadUB m] [MonadUB n] :
    Prop where
  /-- A choice of bits maps to a choice of bits. -/
  choose : ∀ w, φ.map (MonadChoice.choose w) = MonadChoice.choose w
  /-- A choice of a NaN's sign and mantissa maps to one. -/
  chooseNaN : ∀ e mb, φ.map (MonadChoice.chooseNaN e mb) = MonadChoice.chooseNaN e mb
  /-- UB maps to UB, for the same reason. -/
  ub : ∀ {α : Type} (r : String), φ.map (MonadUB.ub r : m α) = MonadUB.ub r

variable [MonadFrame m] [MonadFrame n]

/-- The morphism maps running a computation as a call's frame in `m` to
running its image as a call's frame in `n`, and running a computation as a
tail call's callee in `m` to running its image so in `n`. -/
structure MonadMorphism.MapsFrame : Prop where
  frame : ∀ {α : Type} (x : m α), φ.map (MonadFrame.frame x) = MonadFrame.frame (φ.map x)
  tail : ∀ {α : Type} (x : m α), φ.map (MonadFrame.tail x) = MonadFrame.tail (φ.map x)

/-- A morphism that maps frames maps them in `ExceptT ε m` too. -/
theorem MonadMorphism.except_inFrame (hf : φ.MapsFrame) {ε α : Type} (x : ExceptT ε m α) :
    (φ.except ε).map (inFrame x) = inFrame ((φ.except ε).map x) := by
  simp only [MonadMorphism.except, inFrame, ExceptT.run, ExceptT.mk]
  exact hf.frame _

/-- A morphism that maps frames maps a tail call's callee in `ExceptT ε m`
too. -/
theorem MonadMorphism.except_inTail (hf : φ.MapsFrame) {ε α : Type} (x : ExceptT ε m α) :
    (φ.except ε).map (inTail x) = inTail ((φ.except ε).map x) := by
  simp only [MonadMorphism.except, inTail, ExceptT.run, ExceptT.mk]
  exact hf.tail _

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d m] [DialectDenote d n] [DialectExtCall d m] [DialectExtCall d n]

/-- The morphism maps the hooks of a call's marked places in `m` to the
hooks in `n`. -/
structure MonadMorphism.MapsHooks : Prop where
  resultSlot : ∀ (as : List Attr) (t : d.Ty),
    φ.map (DialectDenote.resultSlot (m := m) as t) = DialectDenote.resultSlot (m := n) as t
  enterArg : ∀ (as : List Attr) (t : d.Ty) (x : toType t),
    φ.map (DialectDenote.enterArg (m := m) as t x) = DialectDenote.enterArg (m := n) as t x
  leaveResult : ∀ (as : List Attr) (t : d.Ty) (slot : Option (toType t)) (x : toType t),
    φ.map (DialectDenote.leaveResult (m := m) as t slot x) =
      DialectDenote.leaveResult (m := n) as t slot x

/-- The morphism maps each op's semantics in `m` to its semantics in `n`:
both what an op that is not a terminator gives and where a terminator
goes. -/
structure MonadMorphism.MapsDenote : Prop where
  denote : ∀ (op : d.Op) (args : HVector toType (sig op)),
    φ.map (DialectDenote.denote (m := m) op args) = DialectDenote.denote (m := n) op args
  exit : ∀ (op : d.Op) (args : HVector toType (sig op)),
    φ.map (DialectDenote.exit (m := m) op args) = DialectDenote.exit (m := n) op args
  pick : ∀ (op : d.Op) (ok : Name → Bool) (args : HVector toType (sig op)),
    φ.map (DialectDenote.pick (m := m) op ok args) = DialectDenote.pick (m := n) op ok args
  resultSlot : ∀ (as : List Attr) (t : d.Ty),
    φ.map (DialectDenote.resultSlot (m := m) as t) = DialectDenote.resultSlot (m := n) as t
  enterArg : ∀ (as : List Attr) (t : d.Ty) (x : toType t),
    φ.map (DialectDenote.enterArg (m := m) as t x) = DialectDenote.enterArg (m := n) as t x
  leaveResult : ∀ (as : List Attr) (t : d.Ty) (slot : Option (toType t)) (x : toType t),
    φ.map (DialectDenote.leaveResult (m := m) as t slot x) =
      DialectDenote.leaveResult (m := n) as t slot x

/-- The morphism maps the external-call rule in `m` to the rule in `n`. -/
def MonadMorphism.MapsExtCall : Prop :=
  ∀ (g : Name) (args : List (DVal d)) (rs : List d.Ty),
    φ.map (DialectExtCall.extCall (m := m) g args rs) = DialectExtCall.extCall (m := n) g args rs

variable {φ}

omit [MonadFrame m] [MonadFrame n] [DecidableEq d.Ty] [DialectCall d] [DialectExtCall d m]
  [DialectExtCall d n] in
/-- A morphism that maps each op's semantics maps the hooks. -/
theorem MonadMorphism.MapsDenote.hooks (h : φ.MapsDenote (d := d)) : φ.MapsHooks (d := d) :=
  ⟨h.resultSlot, h.enterArg, h.leaveResult⟩

omit [MonadFrame m] [MonadFrame n] [DecidableEq d.Ty] [DialectCall d] [DialectExtCall d m]
  [DialectExtCall d n] in
/-- The result slots a call makes map to the slots it makes in the other
monad. -/
theorem MonadMorphism.MapsHooks.resultSlots (h : φ.MapsHooks (d := d)) :
    ∀ (ass : List (List Attr)) (ts : List d.Ty),
      φ.map (resultSlots (m := m) ass ts) = resultSlots (m := n) ass ts
  | as :: ass, t :: ts => by
    simp only [Koan.resultSlots, φ.map_bind, φ.map_pure, h.resultSlot, h.resultSlots ass ts]
  | [], _ => by simp only [Koan.resultSlots, φ.map_pure]
  | _ :: _, [] => by simp only [Koan.resultSlots, φ.map_pure]

omit [MonadFrame m] [MonadFrame n] [DecidableEq d.Ty] [DialectCall d] [DialectExtCall d m]
  [DialectExtCall d n] in
/-- The arguments a callee starts with map to the ones it starts with in
the other monad. -/
theorem MonadMorphism.MapsHooks.enterArgs (h : φ.MapsHooks (d := d)) :
    ∀ (ass : List (List Attr)) (vs : List (DVal d)),
      φ.map (enterArgs (m := m) ass vs) = enterArgs (m := n) ass vs
  | as :: ass, ⟨t, x⟩ :: vs => by
    simp only [Koan.enterArgs, φ.map_bind, φ.map_pure, h.enterArg, h.enterArgs ass vs]
  | [], _ => by simp only [Koan.enterArgs, φ.map_pure]
  | _ :: _, [] => by simp only [Koan.enterArgs, φ.map_pure]

omit [MonadFrame m] [MonadFrame n] [DialectCall d] [DialectExtCall d m] [DialectExtCall d n] in
/-- The results a callee leaves with map to the ones it leaves with in the
other monad. -/
theorem MonadMorphism.MapsHooks.leaveResults (h : φ.MapsHooks (d := d)) :
    ∀ (ass : List (List Attr)) (slots : List (Option (DVal d))) (vs : List (DVal d)),
      φ.map (leaveResults (m := m) ass slots vs) = leaveResults (m := n) ass slots vs
  | as :: ass, slots, ⟨t, x⟩ :: vs => by
    simp only [Koan.leaveResults, φ.map_bind, φ.map_pure, h.leaveResult, h.leaveResults ass]
  | [], _, _ => by simp only [Koan.leaveResults, φ.map_pure]
  | _ :: _, _, [] => by simp only [Koan.leaveResults, φ.map_pure]

omit [DialectCall d] [DialectExtCall d m] [DialectExtCall d n] in
/-- What a call does once its callee is entered maps to what it does in the
other monad, whose callee's body runs by the image of the way it runs. -/
theorem MonadMorphism.except_callBody (h : φ.MapsHooks (d := d)) (hf : φ.MapsFrame)
    (run : Func d → Env d → List (Operation d) → ExceptT Stuck m (Result (List (DVal d) × Nat)))
    (g : Func d) (args : List (DVal d)) (body : List (Operation d)) :
    (φ.except Stuck).map (Func.callBody run g args body) =
      Func.callBody (fun g env os => (φ.except Stuck).map (run g env os)) g args body := by
  rw [Func.callBody, Func.callBody]
  simp only [(φ.except Stuck).map_bind, φ.except_lift, h.resultSlots]
  apply bind_congr
  intro _
  simp only [φ.except_inFrame hf, (φ.except Stuck).map_bind, φ.except_lift, h.enterArgs]
  congr 1
  apply bind_congr
  intro _
  apply bind_congr
  intro r
  split
  · simp only [(φ.except Stuck).map_pure]
  · simp only [(φ.except Stuck).map_bind, (φ.except Stuck).map_pure, φ.except_lift,
      h.leaveResults]

omit [DialectCall d] [DialectExtCall d m] [DialectExtCall d n] in
/-- The frame of a marked external call maps to the frame in the other
monad: the slots, mapped arguments, world answer and results map by the
hooks, the world rule's image, and frames. -/
theorem MonadMorphism.except_extCallAwait (h : φ.MapsHooks (d := d)) (hf : φ.MapsFrame)
    {M : Module d}
    {apply : Module d → Name → List d.Ty → List (DVal d) → List d.Ty →
      (fuel : Nat) → ((k : Nat) → k ≤ fuel → Func d → List (DVal d) → BodyResult d m) →
      BodyResult d m}
    {apply₂ : Module d → Name → List d.Ty → List (DVal d) → List d.Ty →
      (fuel : Nat) → ((k : Nat) → k ≤ fuel → Func d → List (DVal d) → BodyResult d n) →
      BodyResult d n}
    (happly : ∀ (mod : Module d) (name : Name) (params : List d.Ty) (args : List (DVal d))
        (results : List d.Ty) (fuel : Nat)
        (enter : (k : Nat) → k ≤ fuel → Func d → List (DVal d) → BodyResult d m)
        (enter₂ : (k : Nat) → k ≤ fuel → Func d → List (DVal d) → BodyResult d n),
      (∀ k hk f vs, (φ.except Stuck).map (enter k hk f vs) = enter₂ k hk f vs) →
      (φ.except Stuck).map (apply mod name params args results fuel enter) =
        apply₂ mod name params args results fuel enter₂)
    (e : Extern d) (rs ts : List d.Ty) (args : List (DVal d)) (fuel : Nat)
    {enter : (k : Nat) → k ≤ fuel → Func d → List (DVal d) → BodyResult d m}
    {enter₂ : (k : Nat) → k ≤ fuel → Func d → List (DVal d) → BodyResult d n}
    (henter : ∀ k hk f vs, (φ.except Stuck).map (enter k hk f vs) = enter₂ k hk f vs) :
    (φ.except Stuck).map (Func.extCallAwait (m := m) M apply e rs ts args fuel enter) =
      Func.extCallAwait (m := n) M apply₂ e rs ts args fuel enter₂ := by
  by_cases hm : e.marked
  · simp only [Func.extCallAwait, hm, ite_true]
    simp only [(φ.except Stuck).map_bind, φ.except_lift, h.resultSlots]
    apply bind_congr
    intro slots
    simp only [φ.except_inFrame hf, (φ.except Stuck).map_bind, φ.except_lift, h.enterArgs]
    congr 1
    apply bind_congr
    intro args'
    simp only [happly _ _ _ _ _ _ _ _ henter]
    apply bind_congr
    intro r
    cases r with
    | fuelExhausted => simp only [(φ.except Stuck).map_pure]
    | ret p =>
      obtain ⟨vs, k⟩ := p
      simp only
      split
      · simp only [(φ.except Stuck).map_bind, φ.except_lift, h.leaveResults,
          (φ.except Stuck).map_pure]
      · simp only [φ.except_liftExcept]
  · simp only [Func.extCallAwait, hm]
    exact happly _ _ _ _ _ _ _ _ henter

omit [DialectCall d] [DialectExtCall d m] [DialectExtCall d n] in
/-- The interpreter's interactive dispatch maps to the other monad's, the
frame of a marked declaration included. -/
theorem MonadMorphism.except_interactCall (h : φ.MapsHooks (d := d)) (hf : φ.MapsFrame)
    {M : Module d}
    {apply : Module d → Name → List d.Ty → List (DVal d) → List d.Ty →
      (fuel : Nat) → ((k : Nat) → k ≤ fuel → Func d → List (DVal d) → BodyResult d m) →
      BodyResult d m}
    {apply₂ : Module d → Name → List d.Ty → List (DVal d) → List d.Ty →
      (fuel : Nat) → ((k : Nat) → k ≤ fuel → Func d → List (DVal d) → BodyResult d n) →
      BodyResult d n}
    (happly : ∀ (mod : Module d) (name : Name) (params : List d.Ty) (args : List (DVal d))
        (results : List d.Ty) (fuel : Nat)
        (enter : (k : Nat) → k ≤ fuel → Func d → List (DVal d) → BodyResult d m)
        (enter₂ : (k : Nat) → k ≤ fuel → Func d → List (DVal d) → BodyResult d n),
      (∀ k hk f vs, (φ.except Stuck).map (enter k hk f vs) = enter₂ k hk f vs) →
      (φ.except Stuck).map (apply mod name params args results fuel enter) =
        apply₂ mod name params args results fuel enter₂)
    (name : Name) (ts : List d.Ty) (args : List (DVal d)) (rs : List d.Ty)
    (site : List (List Attr)) (fuel : Nat)
    {enter : (k : Nat) → k ≤ fuel → Func d → List (DVal d) → BodyResult d m}
    {enter₂ : (k : Nat) → k ≤ fuel → Func d → List (DVal d) → BodyResult d n}
    (henter : ∀ k hk f vs, (φ.except Stuck).map (enter k hk f vs) = enter₂ k hk f vs) :
    (φ.except Stuck).map
        (CallInteraction.interactCall (m := m) apply M name ts args rs site fuel enter) =
      CallInteraction.interactCall (m := n) apply₂ M name ts args rs site fuel enter₂ := by
  unfold CallInteraction.interactCall
  split
  · next e _ => exact φ.except_extCallAwait h hf happly e rs ts args fuel henter
  · exact happly _ _ _ _ _ _ _ _ henter

omit [DialectCall d] [DialectExtCall d m] [DialectExtCall d n] [DecidableEq d.Ty] in
/-- What a tail call does maps to what it does in the other monad, whose
callee's body runs by the image of the way it runs. -/
theorem MonadMorphism.except_tailBody (h : φ.MapsHooks (d := d)) (hf : φ.MapsFrame)
    (run : Func d → Env d → List (Operation d) → ExceptT Stuck m (Result (List (DVal d) × Nat)))
    (g : Func d) (args : List (DVal d)) (body : List (Operation d)) :
    (φ.except Stuck).map (Func.tailBody run g args body) =
      Func.tailBody (fun g env os => (φ.except Stuck).map (run g env os)) g args body := by
  rw [Func.tailBody, Func.tailBody]
  simp only [(φ.except Stuck).map_bind, φ.except_lift, h.enterArgs, φ.except_inTail hf]

omit [DialectCall d] [DialectExtCall d m] [DialectExtCall d n] in
/-- A call maps to the call in the other monad, whose callee's body runs
by the image of the way it runs, when the morphism maps each op's
semantics, the hooks included, and frames to frames. -/
theorem MonadMorphism.except_callWith (h : φ.MapsDenote (d := d)) (hf : φ.MapsFrame)
    (run : Func d → Env d → List (Operation d) → ExceptT Stuck m (Result (List (DVal d) × Nat)))
    (g : Func d) (args : List (DVal d)) :
    (φ.except Stuck).map (Func.callWith run g args) =
      Func.callWith (fun g env os => (φ.except Stuck).map (run g env os)) g args := by
  rw [Func.callWith, Func.callWith]
  simp only [(φ.except Stuck).map_bind, φ.except_liftExcept]
  apply bind_congr
  intro _
  exact φ.except_callBody h.hooks hf _ _ _ _

/-- Running ops maps to running them in the other monad, calls included,
when the morphism maps frames to frames. -/
theorem Func.runOps_map (h : φ.MapsDenote (d := d)) (hx : φ.MapsExtCall (d := d))
    (hf : φ.MapsFrame) (M : Module d) (fuel : Nat) :
    ∀ (f : Func d) (env : Env d) (os : List (Operation d)),
      (φ.except Stuck).map (Func.runOps (m := m) M fuel f env os) =
        Func.runOps (m := n) M fuel f env os := by
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro f env os
    match fuel, os with
    | 0, _ => simp [Func.runOps, (φ.except Stuck).map_pure]
    | _ + 1, [] => simp [Func.runOps, φ.except_liftExcept]
    | k + 1, o :: os =>
      have hx' : ∀ (g : Name) (args : List (DVal d)) (rs : List d.Ty),
          φ.map (DialectExtCall.extCall (m := m) g args rs) =
            DialectExtCall.extCall (m := n) g args rs := hx
      simp only [Func.runOps]
      all_goals repeat' (first
        | (apply bind_congr; intro _)
        | split
        | simp (disch := omega) only [(φ.except Stuck).map_bind, (φ.except Stuck).map_pure,
            φ.except_liftExcept, φ.except_lift,
            φ.except_tailBody h.hooks hf, φ.except_callWith h hf, h.denote,
            h.exit, h.pick, hx', ih])

/-- The interpreter cannot tell monads apart: a morphism that maps each
op's semantics in `m` to its semantics in `n`, the external-call rule to
the rule, and frames to frames, maps a
function's run in `m` to its run in `n`. -/
theorem Func.run_map (h : φ.MapsDenote (d := d)) (hx : φ.MapsExtCall (d := d)) (hf : φ.MapsFrame)
    (M : Module d) (f : Func d)
    (args : HVector toType (f.params.map (·.2))) (fuel : Nat) :
    (φ.except Stuck).map (f.run M (m := m) args fuel) = f.run M (m := n) args fuel := by
  simp only [Func.run]
  all_goals repeat' (first
    | (apply bind_congr; intro _)
    | split
    | simp only [(φ.except Stuck).map_bind, (φ.except Stuck).map_pure,
        φ.except_callWith h hf, Func.runOps_map h hx hf])

end Koan
