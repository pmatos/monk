import Koan.Execution.CallPlaces

/-!
# Where a call starts its callee, in the set monad

In the set monad a frame changes nothing, so what a call does at the places
of its callee's signature (`Koan.Execution.CallPlaces`) is a sequence of
steps of that monad: its result slots, the arguments its callee receives,
its callee's body, and the results it gives. A tail call's hop gives its
callee its arguments and runs its body (#53's stage 3b). These are the
facts that the set-monad run theorems use: the types the places keep, the
stuck paths, fuel and paths that a call or a tail call has.
-/

namespace Koan

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d]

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
  rfl

/-- In the set monad, with the default hooks, what a call does once its
callee is entered is its callee's body's run. -/
theorem Func.callBody_setM_default (h : HooksDefault d SetM)
    {run : Func d → Env d → List (Operation d) →
      ExceptT Stuck SetM (Result (List (DVal d) × Nat))}
    {g : Func d} {args : List (DVal d)} {body : List (Operation d)} {genv : Env d}
    (hen : g.enter args = .ok (body, genv)) : Func.callBody run g args body = run g genv body := by
  rw [Func.callBody_defaults h hen, inFrame_setM]

omit [DecidableEq d.Ty] in
/-- In the set monad a tail call's frame changes nothing: once its callee
is entered, it gives the callee its arguments and runs the callee's body. -/
theorem Func.tailBody_setM (run : Func d → Env d → List (Operation d) →
      ExceptT Stuck SetM (Result (List (DVal d) × Nat))) (g : Func d) (args : List (DVal d))
    (body : List (Operation d)) :
    Func.tailBody run g args body = (do
      let args' ← ExceptT.lift (enterArgs (m := SetM) g.paramAttrsAll args)
      run g (g.bindParams args') body) := by
  rw [Func.tailBody]
  simp only [inTail_setM]

/-- In the set monad, with the default hooks, a tail call whose callee can
be entered is its callee's body's run, as a tail call's callee was. -/
theorem Func.tailBody_setM_default (h : HooksDefault d SetM)
    {run : Func d → Env d → List (Operation d) →
      ExceptT Stuck SetM (Result (List (DVal d) × Nat))}
    {g : Func d} {args : List (DVal d)} {body : List (Operation d)} {genv : Env d}
    (hen : g.enter args = .ok (body, genv)) : Func.tailBody run g args body = run g genv body := by
  rw [Func.tailBody_defaults h hen, inTail_setM]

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

omit [DecidableEq d.Ty] in
/-- What a tail call does has no stuck path when its callee's body has
none on any arguments of the call's types: the places neither check a type
nor are stuck. -/
theorem NoStuck.tailBody {run : Func d → Env d → List (Operation d) →
      ExceptT Stuck SetM (Result (List (DVal d) × Nat))} {g : Func d} {args : List (DVal d)}
    {body : List (Operation d)}
    (h : ∀ args' : List (DVal d), args'.map (·.1) = args.map (·.1) →
      NoStuck (run g (g.bindParams args') body)) :
    NoStuck (Func.tailBody run g args body) := by
  rw [Func.tailBody_setM]
  exact NoStuck.bind_lift fun a ha => h a (enterArgs_types _ _ ha)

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

omit [DecidableEq d.Ty] in
/-- A tail call runs out of fuel only where its callee's body does: when
every run of one body that runs out of fuel is a run of another that
does, so is every such run of the tail call, whose places take no fuel. -/
theorem Func.tailBody_exhausted {run run' : Func d → Env d → List (Operation d) →
      ExceptT Stuck SetM (Result (List (DVal d) × Nat))} {g : Func d} {args : List (DVal d)}
    {body : List (Operation d)}
    (h : ∀ env, (run g env body).run (.ok (.ok .fuelExhausted)) →
      (run' g env body).run (.ok (.ok .fuelExhausted)))
    (hx : (Func.tailBody run g args body).run (.ok (.ok .fuelExhausted))) :
    (Func.tailBody run' g args body).run (.ok (.ok .fuelExhausted)) := by
  rw [Func.tailBody_setM] at hx ⊢
  obtain ⟨a, ha, hx⟩ := run_lift_bind.1 hx |>.resolve_right fun ⟨_, _, he⟩ => nomatch he
  exact run_lift_bind.2 (.inl ⟨a, ha, h _ hx⟩)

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

omit [DecidableEq d.Ty] in
/-- What a tail call does has a path when its places are total and its
callee's body has a path on any arguments of the call's types. -/
theorem HasPath.tailBody (hk : HooksTotal d) {run : Func d → Env d → List (Operation d) →
      ExceptT Stuck SetM (Result (List (DVal d) × Nat))} {g : Func d} {args : List (DVal d)}
    {body : List (Operation d)}
    (h : ∀ args' : List (DVal d), args'.map (·.1) = args.map (·.1) →
      HasPath (run g (g.bindParams args') body)) :
    HasPath (Func.tailBody run g args body) := by
  rw [Func.tailBody_setM]
  exact HasPath.bind_lift (hk.enterArgs _ _) fun a ha => h a (enterArgs_types _ _ ha)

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
