import Koan.Execution.RunParts
import Koan.Execution.SetRuns
import Koan.Execution.Propagation
import Koan.Syntax.FuncAttrs

/-!
# Where a call starts its callee

The interpreter starts a function of the module in one way at each place
that is not a tail call: a call of a fixed or a picked callee, a callback
that a world makes, and the run's first function. `Func.callWith` is that
one way, and it runs what a call does at the places of its callee's
signature (`DialectDenote.resultSlot`, `enterArg` and `leaveResult`, #53):

* The arguments are checked against the callee's parameter types, and the
  callee's entry block is found, before anything else, so that a call that
  is stuck is stuck before any memory changes.
* In the frame where the call starts, each result gets its slot, in order.
  A run's first function, and a callback that a world makes, start where
  no koan function has a frame of its own: a slot made there lives as long
  as the run.
* The callee's frame is entered. Each argument becomes, in order, what the
  callee receives at its parameter, and the callee runs from its entry
  block, in an environment that binds each parameter to it.
* When the callee returns, each value it returns becomes, in order, the
  call's result, given its slot, and only then is the callee's frame left.
  When the callee made tail calls, that frame is the last tail callee's,
  which it kept (`docs/decisions/semantics-m1-call-ledger-tail.md`).

None of this takes a step of fuel. A dialect that leaves the three
operations at their defaults has the call it had before them
(`Func.callBody_defaults`): no slot, and each argument and result as it
is. A tail call does not start its callee here: its callee runs in the
frame that replaces its caller's and keeps it, and the second PR of stage
3b of #53 gives it its arguments through their places.

A run theorem that is about calls reasons about `Func.callWith` and
`Func.callBody` through the lemmas of its layer, not through their
unfolding.
-/

namespace Koan

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] {m : Type → Type}
  [Monad m] [DialectDenote d m]

/-- The slots of results of the types `ts`, whose attributes are `as`, in
order: each the memory that the call fills for it, if any. -/
def resultSlots : List (List Attr) → List d.Ty → m (List (Option (DVal d)))
  | as :: ass, t :: ts => do
    let o ← DialectDenote.resultSlot as t
    let os ← resultSlots ass ts
    pure (o.map (⟨t, ·⟩) :: os)
  | _, _ => pure []

/-- What a callee receives for the arguments `vs` of parameters whose
attributes are `as`, in order. -/
def enterArgs : List (List Attr) → List (DVal d) → m (List (DVal d))
  | as :: ass, ⟨t, x⟩ :: vs => do
    let y ← DialectDenote.enterArg as t x
    let ys ← enterArgs ass vs
    pure (⟨t, y⟩ :: ys)
  | _, vs => pure vs

/-- A slot as a value of the type `t`, when it is one. -/
def slotAt (t : d.Ty) : Option (DVal d) → Option (toType t)
  | some ⟨t', y⟩ => if h : t' = t then some (h ▸ y) else none
  | none => none

/-- The call's results for the values `vs` that the callee returns, given
the results' attributes `as` and slots, in order. -/
def leaveResults : List (List Attr) → List (Option (DVal d)) → List (DVal d) → m (List (DVal d))
  | as :: ass, slots, ⟨t, x⟩ :: vs => do
    let y ← DialectDenote.leaveResult as t (slotAt t (slots.headD none)) x
    let ys ← leaveResults ass slots.tail vs
    pure (⟨t, y⟩ :: ys)
  | _, _, vs => pure vs

variable [MonadFrame m]

/-- What a call of `g` on the values `args` does once its callee's entry
block `body` is found: each result gets its slot, and then, in the
callee's frame, the callee receives its arguments, runs by `run`, and
gives the call's results. -/
@[irreducible] def Func.callBody (run : Func d → Env d → List (Operation d) →
      ExceptT Stuck m (Result (List (DVal d) × Nat)))
    (g : Func d) (args : List (DVal d)) (body : List (Operation d)) :
    ExceptT Stuck m (Result (List (DVal d) × Nat)) := do
  let slots ← ExceptT.lift (resultSlots g.resultAttrsAll g.results)
  inFrame do
    let args' ← ExceptT.lift (enterArgs g.paramAttrsAll args)
    match ← run g (g.bindParams args') body with
    | .fuelExhausted => pure .fuelExhausted
    | .ret (vs, k) => do
      let ws ← ExceptT.lift (leaveResults g.resultAttrsAll slots vs)
      pure (.ret (ws, k))

/-- A call of the function `g` of the module on the values `args`, whose
body runs by `run`: the arguments are checked, and then the call does
what `Func.callBody` says. -/
@[irreducible] def Func.callWith (run : Func d → Env d → List (Operation d) →
      ExceptT Stuck m (Result (List (DVal d) × Nat)))
    (g : Func d) (args : List (DVal d)) : ExceptT Stuck m (Result (List (DVal d) × Nat)) := do
  let (body, _) ← liftExcept (g.enter args)
  Func.callBody run g args body

/-- A call whose callee can be entered does what its body says. -/
theorem Func.callWith_ok [LawfulMonad m] {run : Func d → Env d → List (Operation d) →
      ExceptT Stuck m (Result (List (DVal d) × Nat))} {g : Func d} {args : List (DVal d)}
    {body : List (Operation d)} {genv : Env d} (hen : g.enter args = .ok (body, genv)) :
    Func.callWith run g args = Func.callBody run g args body := by
  rw [Func.callWith, hen]
  exact pure_bind _ _

omit [DecidableEq d.Ty] [DialectSignature d] [DialectDenote d m] [MonadFrame m] in
/-- An error, then anything, is the error. -/
theorem liftExcept_error_bind [LawfulMonad m] {α β : Type} (st : Stuck)
    (k : α → ExceptT Stuck m β) :
    (liftExcept (.error st : Except Stuck α) : ExceptT Stuck m α) >>= k = liftExcept (.error st) :=
  ExceptT.ext (by simp [liftExcept, ExceptT.run_throw])

/-- A call whose callee cannot be entered is stuck there. -/
theorem Func.callWith_error [LawfulMonad m] {run : Func d → Env d → List (Operation d) →
      ExceptT Stuck m (Result (List (DVal d) × Nat))} {g : Func d} {args : List (DVal d)}
    {st : Stuck} (hen : g.enter args = .error st) :
    Func.callWith run g args = liftExcept (.error st) := by
  rw [Func.callWith, hen]
  exact liftExcept_error_bind _ _

/-- A call, then `k`: the callee's entry, then what its body says, then
`k`. -/
theorem Func.callWith_bind [LawfulMonad m] {β : Type} {run : Func d → Env d → List (Operation d) →
      ExceptT Stuck m (Result (List (DVal d) × Nat))} {g : Func d} {args : List (DVal d)}
    {k : Result (List (DVal d) × Nat) → ExceptT Stuck m β} :
    Func.callWith run g args >>= k =
      liftExcept (g.enter args) >>= fun p => Func.callBody run g args p.1 >>= k := by
  cases hen : g.enter args with
  | ok p =>
    obtain ⟨body, genv⟩ := p
    rw [Func.callWith_ok hen]
    simp [liftExcept]
  | error st => rw [Func.callWith_error hen, liftExcept_error_bind, liftExcept_error_bind]

/-! # The defaults give the call they gave before -/

/-- The three operations of a call's places as their defaults: no slot,
and each argument and result as it is. -/
class HooksDefault (d : Dialect) [TyDenote d.Ty] [DialectSignature d] (m : Type → Type)
    [Monad m] [DialectDenote d m] : Prop where
  resultSlot : ∀ as t, DialectDenote.resultSlot (d := d) (m := m) as t = pure none
  enterArg : ∀ as t x, DialectDenote.enterArg (d := d) (m := m) as t x = pure x
  leaveResult : ∀ as t s x, DialectDenote.leaveResult (d := d) (m := m) as t s x = pure x

omit [DecidableEq d.Ty] [MonadFrame m] in
theorem HooksDefault.resultSlots_eq [LawfulMonad m] (h : HooksDefault d m) :
    ∀ (as : List (List Attr)) (ts : List d.Ty), ∃ os,
      (resultSlots as ts : m (List (Option (DVal d)))) = pure os
  | as :: ass, t :: ts => by
    obtain ⟨os, hos⟩ := h.resultSlots_eq ass ts
    exact ⟨none :: os, by simp [resultSlots, h.resultSlot, hos]⟩
  | [], _ => ⟨[], by simp [resultSlots]⟩
  | _ :: _, [] => ⟨[], by simp [resultSlots]⟩

omit [DecidableEq d.Ty] [MonadFrame m] in
theorem HooksDefault.enterArgs_eq [LawfulMonad m] (h : HooksDefault d m) :
    ∀ (as : List (List Attr)) (vs : List (DVal d)), (enterArgs as vs : m (List (DVal d))) = pure vs
  | as :: ass, ⟨t, x⟩ :: vs => by simp [enterArgs, h.enterArg, h.enterArgs_eq ass vs]
  | [], _ => by simp [enterArgs]
  | _ :: _, [] => by simp [enterArgs]

omit [MonadFrame m] in
theorem HooksDefault.leaveResults_eq [LawfulMonad m] (h : HooksDefault d m) :
    ∀ (as : List (List Attr)) (slots : List (Option (DVal d))) (vs : List (DVal d)),
      (leaveResults as slots vs : m (List (DVal d))) = pure vs
  | as :: ass, slots, ⟨t, x⟩ :: vs => by simp [leaveResults, h.leaveResult, h.leaveResults_eq ass _ vs]
  | [], _, _ => by simp [leaveResults]
  | _ :: _, _, [] => by simp [leaveResults]

/-- With the three operations at their defaults, a call whose callee can
be entered runs the callee's body in a frame of its own, as it did before
them. -/
theorem Func.callBody_defaults [LawfulMonad m] (h : HooksDefault d m)
    {run : Func d → Env d → List (Operation d) → ExceptT Stuck m (Result (List (DVal d) × Nat))}
    {g : Func d} {args : List (DVal d)} {body : List (Operation d)} {genv : Env d}
    (hen : g.enter args = .ok (body, genv)) :
    Func.callBody run g args body = inFrame (run g genv body) := by
  have hg : genv = g.bindParams args := Func.enter_env hen
  obtain ⟨os, hos⟩ := h.resultSlots_eq g.resultAttrsAll g.results
  rw [Func.callBody, hos, hg]
  simp only [h.enterArgs_eq, h.leaveResults_eq, ExceptT.lift_pure, pure_bind]
  congr 1
  conv => rhs; rw [← bind_pure (run g (g.bindParams args) body)]
  congr 1
  funext r
  rcases r with _ | ⟨vs, k⟩ <;> rfl

/-! # Calls in the set monad -/

section SetM

open SetM

variable [DialectDenote d SetM]

/-- In the set monad a call's frame changes nothing: once its callee is
entered, a call makes its result slots, gives the callee its arguments,
runs the callee's body, and gives the call's results, in order. -/
theorem Func.callBody_setM (run : Func d → Env d → List (Operation d) →
      ExceptT Stuck SetM (Result (List (DVal d) × Nat))) (g : Func d) (args : List (DVal d))
    (body : List (Operation d)) :
    Func.callBody run g args body = (do
      let slots ← ExceptT.lift (resultSlots (m := SetM) g.resultAttrsAll g.results)
      let args' ← ExceptT.lift (enterArgs (m := SetM) g.paramAttrsAll args)
      match ← run g (g.bindParams args') body with
      | .fuelExhausted => pure .fuelExhausted
      | .ret (vs, k) => do
        let ws ← ExceptT.lift (leaveResults (m := SetM) g.resultAttrsAll slots vs)
        pure (.ret (ws, k))) := by
  rw [Func.callBody]
  simp only [inFrame_setM]

/-- In the set monad, with the default hooks, what a call does once its
callee is entered is its callee's body's run. -/
theorem Func.callBody_setM_default (h : HooksDefault d SetM)
    {run : Func d → Env d → List (Operation d) →
      ExceptT Stuck SetM (Result (List (DVal d) × Nat))}
    {g : Func d} {args : List (DVal d)} {body : List (Operation d)} {genv : Env d}
    (hen : g.enter args = .ok (body, genv)) : Func.callBody run g args body = run g genv body := by
  rw [Func.callBody_defaults h hen, inFrame_setM]

omit [DecidableEq d.Ty] in
/-- The arguments a callee receives have the types of the call's. -/
theorem enterArgs_types : ∀ (ass : List (List Attr)) (vs : List (DVal d)) {vs' : List (DVal d)},
    enterArgs (m := SetM) ass vs (.ok vs') → vs'.map (·.1) = vs.map (·.1)
  | as :: ass, ⟨t, x⟩ :: vs, vs', h => by
    simp only [enterArgs] at h
    obtain ⟨_, -, ⟨ws, hws, h⟩ | ⟨_, -, h⟩⟩ | ⟨_, -, h⟩ := h
    · cases h
      simp only [List.map_cons, enterArgs_types ass vs hws]
    · cases h
    · cases h
  | [], _, _, h => by cases h; rfl
  | _ :: _, [], _, h => by cases h; rfl

/-- The call's results have the types of the values its callee returns. -/
theorem leaveResults_types : ∀ (ass : List (List Attr)) (slots : List (Option (DVal d)))
    (vs : List (DVal d)) {ws : List (DVal d)},
    leaveResults (m := SetM) ass slots vs (.ok ws) → ws.map (·.1) = vs.map (·.1)
  | as :: ass, slots, ⟨t, x⟩ :: vs, ws, h => by
    simp only [leaveResults] at h
    obtain ⟨_, -, ⟨ys, hys, h⟩ | ⟨_, -, h⟩⟩ | ⟨_, -, h⟩ := h
    · cases h
      simp only [List.map_cons, leaveResults_types ass _ vs hys]
    · cases h
    · cases h
  | [], _, _, _, h => by cases h; rfl
  | _ :: _, _, [], _, h => by cases h; rfl

/-- No path of what a call does once its callee is entered is stuck when
no path of its callee's body is, on any arguments of the call's types. -/
theorem NoStuck.callBody {run : Func d → Env d → List (Operation d) →
      ExceptT Stuck SetM (Result (List (DVal d) × Nat))} {g : Func d} {args : List (DVal d)}
    {body : List (Operation d)}
    (h : ∀ args' : List (DVal d), args'.map (·.1) = args.map (·.1) →
      NoStuck (run g (g.bindParams args') body)) :
    NoStuck (Func.callBody run g args body) := by
  rw [Func.callBody_setM]
  refine NoStuck.bind_lift fun _ _ => NoStuck.bind_lift fun a ha =>
    NoStuck.bind (h a (enterArgs_types _ _ ha)) fun r _ => ?_
  match r with
  | .fuelExhausted => exact NoStuck.pure'
  | .ret _ => exact NoStuck.bind_lift fun _ _ => NoStuck.pure'

/-- A call runs out of fuel only where its callee's body does: when every
run of one body that runs out of fuel is a run of another that does, so is
every such run of the call. -/
theorem Func.callBody_exhausted {run run' : Func d → Env d → List (Operation d) →
      ExceptT Stuck SetM (Result (List (DVal d) × Nat))} {g : Func d} {args : List (DVal d)}
    {body : List (Operation d)}
    (h : ∀ env, (run g env body).run (.ok (.ok .fuelExhausted)) →
      (run' g env body).run (.ok (.ok .fuelExhausted)))
    (hx : (Func.callBody run g args body).run (.ok (.ok .fuelExhausted))) :
    (Func.callBody run' g args body).run (.ok (.ok .fuelExhausted)) := by
  rw [Func.callBody_setM] at hx ⊢
  obtain ⟨slots, hs, hx⟩ := run_lift_bind.1 hx |>.resolve_right fun ⟨_, _, he⟩ => nomatch he
  obtain ⟨a, ha, hx⟩ := run_lift_bind.1 hx |>.resolve_right fun ⟨_, _, he⟩ => nomatch he
  refine run_lift_bind.2 (.inl ⟨slots, hs, run_lift_bind.2 (.inl ⟨a, ha, ?_⟩)⟩)
  rcases (run_bind _ _ _).1 hx with ⟨r, hr, hk⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩
  · match r, hr, hk with
    | .fuelExhausted, hr, _ => exact (run_bind _ _ _).2 (.inl ⟨_, h _ hr, rfl⟩)
    | .ret _, _, hk =>
      rcases run_lift_bind.1 hk with ⟨_, _, hk⟩ | ⟨_, _, he⟩
      · cases hk
      · cases he
  · cases he
  · cases he

namespace HooksTotal

variable (hk : HooksTotal d)
include hk

omit [DecidableEq d.Ty] in
/-- Making a call's result slots has a way to end. -/
theorem resultSlots : ∀ (ass : List (List Attr)) (ts : List d.Ty),
    ∃ e, Koan.resultSlots (m := SetM) ass ts e
  | as :: ass, t :: ts => by
    obtain ⟨e, he⟩ := hk.resultSlot as t
    simp only [Koan.resultSlots]
    cases e with
    | ok o =>
      obtain ⟨e', he'⟩ := resultSlots ass ts
      cases e' with
      | ok os => exact ⟨_, .inl ⟨o, he, .inl ⟨os, he', rfl⟩⟩⟩
      | ub r => exact ⟨_, .inl ⟨o, he, .inr ⟨r, he', rfl⟩⟩⟩
    | ub r => exact ⟨_, .inr ⟨r, he, rfl⟩⟩
  | [], _ => ⟨_, rfl⟩
  | _ :: _, [] => ⟨_, rfl⟩

omit [DecidableEq d.Ty] in
/-- Giving a callee its arguments has a way to end. -/
theorem enterArgs : ∀ (ass : List (List Attr)) (vs : List (DVal d)),
    ∃ e, Koan.enterArgs (m := SetM) ass vs e
  | as :: ass, ⟨t, x⟩ :: vs => by
    obtain ⟨e, he⟩ := hk.enterArg as t x
    simp only [Koan.enterArgs]
    cases e with
    | ok y =>
      obtain ⟨e', he'⟩ := enterArgs ass vs
      cases e' with
      | ok ys => exact ⟨_, .inl ⟨y, he, .inl ⟨ys, he', rfl⟩⟩⟩
      | ub r => exact ⟨_, .inl ⟨y, he, .inr ⟨r, he', rfl⟩⟩⟩
    | ub r => exact ⟨_, .inr ⟨r, he, rfl⟩⟩
  | [], _ => ⟨_, rfl⟩
  | _ :: _, [] => ⟨_, rfl⟩

/-- Giving a call its results has a way to end. -/
theorem leaveResults : ∀ (ass : List (List Attr)) (slots : List (Option (DVal d)))
    (vs : List (DVal d)), ∃ e, Koan.leaveResults (m := SetM) ass slots vs e
  | as :: ass, slots, ⟨t, x⟩ :: vs => by
    obtain ⟨e, he⟩ := hk.leaveResult as t (slotAt t (slots.headD none)) x
    simp only [Koan.leaveResults]
    cases e with
    | ok y =>
      obtain ⟨e', he'⟩ := leaveResults ass slots.tail vs
      cases e' with
      | ok ys => exact ⟨_, .inl ⟨y, he, .inl ⟨ys, he', rfl⟩⟩⟩
      | ub r => exact ⟨_, .inl ⟨y, he, .inr ⟨r, he', rfl⟩⟩⟩
    | ub r => exact ⟨_, .inr ⟨r, he, rfl⟩⟩
  | [], _, _ => ⟨_, rfl⟩
  | _ :: _, _, [] => ⟨_, rfl⟩

omit [DecidableEq d.Ty] hk in
/-- The default hooks have a way to end. -/
theorem of_default (h : HooksDefault d SetM) : HooksTotal d where
  resultSlot as t := ⟨_, by rw [h.resultSlot]; rfl⟩
  enterArg as t x := ⟨_, by rw [h.enterArg]; rfl⟩
  leaveResult as t slot x := ⟨_, by rw [h.leaveResult]; rfl⟩

end HooksTotal

/-- What a call does once its callee is entered has a path when its hooks
are total and its callee's body has a path on any arguments of the call's
types. -/
theorem HasPath.callBody (hk : HooksTotal d) {run : Func d → Env d → List (Operation d) →
      ExceptT Stuck SetM (Result (List (DVal d) × Nat))} {g : Func d} {args : List (DVal d)}
    {body : List (Operation d)}
    (h : ∀ args' : List (DVal d), args'.map (·.1) = args.map (·.1) →
      HasPath (run g (g.bindParams args') body)) :
    HasPath (Func.callBody run g args body) := by
  rw [Func.callBody_setM]
  refine HasPath.bind_lift (hk.resultSlots _ _) fun _ _ =>
    HasPath.bind_lift (hk.enterArgs _ _) fun a ha => ?_
  obtain ⟨e, he⟩ := h a (enterArgs_types _ _ ha)
  match e, he with
  | .ub r, he => exact ⟨.ub r, (run_bind _ _ _).2 (.inr (.inr ⟨r, he, rfl⟩))⟩
  | .ok (.error st), he => exact ⟨_, (run_bind _ _ _).2 (.inr (.inl ⟨st, he, rfl⟩))⟩
  | .ok (.ok .fuelExhausted), he => exact HasPath.bind_ok he HasPath.pure'
  | .ok (.ok (.ret _)), he =>
    exact HasPath.bind_ok he (HasPath.bind_lift (hk.leaveResults _ _ _) fun _ _ => HasPath.pure')

/-- A path of a call does what its callee's body says once the callee is
entered, or is stuck where the callee cannot be entered. -/
theorem Func.callWith_run (run : Func d → Env d → List (Operation d) →
      ExceptT Stuck SetM (Result (List (DVal d) × Nat))) (g : Func d) (args : List (DVal d))
    (e : Ev (Except Stuck (Result (List (DVal d) × Nat)))) :
    (Func.callWith run g args).run e ↔
      (∃ p, g.enter args = .ok p ∧ (Func.callBody run g args p.1).run e) ∨
      (∃ st, g.enter args = .error st ∧ e = .ok (.error st)) := by
  cases hen : g.enter args with
  | ok p =>
    obtain ⟨body, genv⟩ := p
    rw [Func.callWith_ok hen]
    exact ⟨fun h => .inl ⟨_, rfl, h⟩, by rintro (⟨_, h, hr⟩ | ⟨_, h, _⟩) <;> cases h; exact hr⟩
  | error st =>
    rw [Func.callWith_error hen, run_liftExcept]
    exact ⟨fun h => .inr ⟨_, rfl, h⟩, by rintro (⟨_, h, _⟩ | ⟨_, h, he⟩) <;> cases h; exact he⟩

/-- A path of a call, then `k`, that is not stuck goes through the
callee's entry. -/
theorem Func.callWith_bind_run {β : Type} {run : Func d → Env d → List (Operation d) →
      ExceptT Stuck SetM (Result (List (DVal d) × Nat))} {g : Func d} {args : List (DVal d)}
    {k : Result (List (DVal d) × Nat) → ExceptT Stuck SetM β} {e : Ev (Except Stuck β)}
    (hne : Ev.NotStuck e) :
    (Func.callWith run g args >>= k).run e ↔
      ∃ p, g.enter args = .ok p ∧ (Func.callBody run g args p.1 >>= k).run e := by
  rw [Func.callWith_bind, run_liftExcept_bind hne]

end SetM

end Koan
