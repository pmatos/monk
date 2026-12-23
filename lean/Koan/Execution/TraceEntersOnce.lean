import Koan.Execution.TraceEnters
import Koan.Execution.TraceHooksLift

/-!
# Calls that enter their callees in one way

Two entries of a call on the same arguments, from the same traced state, end
in the same state with the same callee's environment (`EntersOnce`) when what
the call does at each place of a signature ends well in at most one value and
state (`TraceM.OkOnce`), whatever acts it shows (`EntersOnce.of_okOnce`).
This holds of hooks that the traced layer lifts from rules with memory of at
most one outcome (`SetM.Determinate`), such as the core's `byval` and `sret`
copies (#53), which allocate and copy as the memories say
(`EntersOnce.ofLift`).
-/

namespace Koan

open Memory

variable {A σ α β : Type}

/-- A traced computation ends well in at most one value and state from each
state, whatever acts it shows. -/
def TraceM.OkOnce (x : TraceM A σ α) : Prop :=
  ∀ {s : σ} {a a' : α} {t t' : List A} {s₁ s₁' : σ},
    x s (.ok (a, t, s₁)) → x s (.ok (a', t', s₁')) → a = a' ∧ s₁ = s₁'

/-- Pure values and binds keep computations that end well in at most one
value and state. -/
theorem TraceM.OkOnce.bindRelation :
    BindRelation (m := TraceM A σ) (n := TraceM A σ) fun x _ => TraceM.OkOnce x where
  pure _ := fun h h' => by cases h; cases h'; exact ⟨rfl, rfl⟩
  bind {_ _ x _ f _} hx hf {s b b' t t' s₂ s₂'} h h' := by
    rcases (TraceM.bind_apply x f s _).1 h with ⟨a, t₁, s₁, e, h₁, hf₁, he⟩ | ⟨_, _, _, he⟩
    · rcases (TraceM.bind_apply x f s _).1 h' with ⟨a', t₁', s₁', e', h₁', hf₁', he'⟩ |
        ⟨_, _, _, he'⟩
      · obtain ⟨rfl, rfl⟩ := hx h₁ h₁'
        rcases e with ⟨_, _⟩ | ⟨c, u, w⟩ <;> cases he
        rcases e' with ⟨_, _⟩ | ⟨c', u', w'⟩ <;> cases he'
        exact hf a hf₁ hf₁'
      · cases he'
    · cases he

/-- A computation of the state layer over the set monad has at most one
outcome from each state. -/
def SetM.Determinate (c : StateT σ SetM α) : Prop :=
  ∀ (S : σ) (e e' : Ev (α × σ)), c S e → c S e' → e = e'

namespace SetM.Determinate

/-- A pure value has one outcome. -/
theorem pure (a : α) : SetM.Determinate (Pure.pure a : StateT σ SetM α) := fun _ _ _ h h' => by
  cases h; cases h'; rfl

/-- UB has one outcome. -/
theorem ub (r : String) : SetM.Determinate (MonadUB.ub r : StateT σ SetM α) := fun _ _ _ h h' => by
  cases h; cases h'; rfl

/-- A computation that gives its state's value at once has one outcome. -/
theorem of_fun (g : σ → α × σ) : SetM.Determinate (fun S => Pure.pure (g S) : StateT σ SetM α) :=
  fun _ _ _ h h' => by cases h; cases h'; rfl

/-- A bind of computations of at most one outcome has at most one. -/
theorem bind {c : StateT σ SetM α} {f : α → StateT σ SetM β} (hc : SetM.Determinate c)
    (hf : ∀ a, SetM.Determinate (f a)) : SetM.Determinate (c >>= f) := fun S e e' h h' => by
  rcases (SetM.stateBind_apply c f S e).1 h with ⟨a, S₁, h₁, hf₁⟩ | ⟨r, h₁, rfl⟩ <;>
    rcases (SetM.stateBind_apply c f S e').1 h' with ⟨a', S₁', h₁', hf₁'⟩ | ⟨r', h₁', rfl⟩
  · cases hc _ _ _ h₁ h₁'
    exact hf a _ _ _ hf₁ hf₁'
  · cases hc _ _ _ h₁ h₁'
  · cases hc _ _ _ h₁ h₁'
  · cases hc _ _ _ h₁ h₁'; rfl

/-- Mapping the result of a computation of at most one outcome keeps it. -/
theorem map (g : α → β) {c : StateT σ SetM α} (hc : SetM.Determinate c) :
    SetM.Determinate (g <$> c) := by
  rw [map_eq_pure_bind]
  exact hc.bind fun a => SetM.Determinate.pure (g a)

/-- A computation with memory of at most one outcome, lifted onto the
traced state, ends well in at most one value and state. -/
theorem liftMem {N : Type} {w : N → Nat} {c : StateT (Memories N w) SetM α}
    (hc : SetM.Determinate c) : TraceM.OkOnce (TraceM.liftMem (A := A) c) := fun h h' => by
  rcases h with ⟨a, S, h₁, he⟩ | ⟨_, _, he⟩ <;> cases he
  rcases h' with ⟨a', S', h₁', he'⟩ | ⟨_, _, he'⟩ <;> cases he'
  cases hc _ _ _ h₁ h₁'
  exact ⟨rfl, rfl⟩

end SetM.Determinate

variable {B : Type} {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem]
  {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d]

omit [DecidableEq d.Ty] in
/-- Hooks whose computations end well in at most one value and state enter
their callees in one way. -/
theorem EntersOnce.of_okOnce [DialectDenote d (TraceM B (TraceState Mem unit))]
    (h : HooksRelated d (m := TraceM B (TraceState Mem unit)) (n := TraceM B (TraceState Mem unit))
      fun x _ => TraceM.OkOnce x) :
    EntersOnce B Mem unit d :=
  ⟨fun ⟨_, _, _, _, _, hs, he, henv, _⟩ ⟨_, _, _, _, _, hs', he', henv', _⟩ => by
      obtain ⟨rfl, rfl⟩ := h.resultSlots TraceM.OkOnce.bindRelation _ _ hs hs'
      obtain ⟨rfl, rfl⟩ := h.enterArgs TraceM.OkOnce.bindRelation _ _ he he'
      exact ⟨rfl, henv.trans henv'.symm⟩,
   fun ⟨_, he, henv⟩ ⟨_, he', henv'⟩ => by
      obtain ⟨rfl, rfl⟩ := h.enterArgs TraceM.OkOnce.bindRelation _ _ he he'
      exact ⟨rfl, henv.trans henv'.symm⟩⟩

variable [DialectEffects d] [DialectMemDenote d] [DialectTrace d]

variable (d) in
/-- What a call does at each place of a signature has at most one outcome
with memory, wherever a run names the dialect's memories. -/
def MemHooksDeterminate : Prop :=
  ∀ {N : Type} [DecidableEq N] (lay : N → MemLayout) (ρ : DialectEffects.Mem d → N)
    (L : RunItems),
    letI := DialectMemDenote.denoteAt (d := d) lay ρ L
    HooksRelated d (m := StateT (Memories N (unitsOf lay)) SetM)
      (n := StateT (Memories N (unitsOf lay)) SetM) fun c _ => SetM.Determinate c

omit [DecidableEq d.Ty] in
/-- Calls of a dialect whose traced layer lifts its hooks from rules with
memory of at most one outcome enter their callees in one way, in the layer of
marked traces, wherever a run names the dialect's memories. -/
theorem EntersOnce.ofLift (hl : TraceHooksLift d) (ho : MemHooksDeterminate d) {N : Type}
    [DecidableEq N] (lay : N → MemLayout) (ρ : DialectEffects.Mem d → N) (L : RunItems) :
    letI := DialectTrace.stepAt (d := d) lay ρ L
    EntersOnce (Step (DialectTrace.Acts d)) N (unitsOf lay) d := by
  letI := DialectMemDenote.denoteAt (d := d) lay ρ L
  letI := DialectTrace.traceAt (d := d) lay ρ L
  have h := hl lay ρ L
  have o := ho lay ρ L
  letI := DialectTrace.stepAt (d := d) lay ρ L
  refine EntersOnce.of_okOnce ⟨fun as t => ?_, fun as t x => ?_, fun as t s x => ?_⟩
  · show TraceM.OkOnce (TraceM.mapActs _ (DialectDenote.resultSlot
      (m := TraceM (DialectTrace.Acts d) (TraceState N (unitsOf lay))) as t))
    rw [h.resultSlot as t, TraceM.mapActs_liftMem]
    exact SetM.Determinate.liftMem (o.resultSlot as t)
  · show TraceM.OkOnce (TraceM.mapActs _ (DialectDenote.enterArg
      (m := TraceM (DialectTrace.Acts d) (TraceState N (unitsOf lay))) as t x))
    rw [h.enterArg as t x, TraceM.mapActs_liftMem]
    exact SetM.Determinate.liftMem (o.enterArg as t x)
  · show TraceM.OkOnce (TraceM.mapActs _ (DialectDenote.leaveResult
      (m := TraceM (DialectTrace.Acts d) (TraceState N (unitsOf lay))) as t s x))
    rw [h.leaveResult as t s x, TraceM.mapActs_liftMem]
    exact SetM.Determinate.liftMem (o.leaveResult as t s x)

end Koan
