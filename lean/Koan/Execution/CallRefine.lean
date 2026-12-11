import Koan.Execution.BlackBox

/-!
# A call with hooks, refined

A call runs its dialect's hooks around its callee's body
(`Func.callBody`): it makes its result slots, gives the callee its
arguments, runs the body, and gives the call's results. When the hooks are
monotone (`HooksMonotone`), a call on arguments that refine others is
allowed by the call on those others whenever its callee's body is:

* both make their result slots by the same computation, on no operand, so
  the source can make the slots that the target makes;
* the source's callee receives arguments that the target's refine, or the
  source hits UB;
* the source's body, on an environment that the target's refines, allows
  the target's body;
* the source's call gives results that the target's refine, with the same
  slots, or the source hits UB.
-/

namespace Koan

open SetM

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d]
  [DialectDenote d SetM] [TyRefinement d.Ty]

namespace HooksMonotone

variable (hm : HooksMonotone d)
include hm

omit [DecidableEq d.Ty] in
/-- Giving a callee arguments that refine others is allowed by giving it
those others. -/
theorem enterArgs : ∀ (ass : List (List Attr)) {vs vs' : List (DVal d)}, vs ⊑ vs' →
    SetM.IsRefinedBy (· ⊑ ·) (Koan.enterArgs (m := SetM) ass vs)
      (Koan.enterArgs (m := SetM) ass vs')
  | [], _, _, h => fun _ he => by cases he; exact ⟨_, rfl, h⟩
  | _ :: _, [], [], _ => fun _ he => by cases he; exact ⟨_, rfl, trivial⟩
  | as :: ass, ⟨t, x⟩ :: vs, ⟨t', x'⟩ :: vs', ⟨⟨htt, hx⟩, hvs⟩ => by
    cases htt
    intro e he
    simp only [Koan.enterArgs] at he ⊢
    rcases he with ⟨y', hy', he⟩ | ⟨r, hr, rfl⟩
    · obtain ⟨e₀, he₀, hle⟩ := hm.enterArg as t x x' hx _ hy'
      match e₀, he₀, hle with
      | .ub r, he₀, _ => exact ⟨.ub r, .inr ⟨r, he₀, rfl⟩, trivial⟩
      | .ok y, he₀, hy =>
        rcases he with ⟨ys', hys', he⟩ | ⟨r, hr, rfl⟩
        · cases he
          obtain ⟨e₁, he₁, hle₁⟩ := enterArgs ass hvs _ hys'
          match e₁, he₁, hle₁ with
          | .ub r, he₁, _ => exact ⟨.ub r, .inl ⟨y, he₀, .inr ⟨r, he₁, rfl⟩⟩, trivial⟩
          | .ok ys, he₁, hys =>
            exact ⟨.ok (⟨t, y⟩ :: ys), .inl ⟨y, he₀, .inl ⟨ys, he₁, rfl⟩⟩, ⟨⟨rfl, hy⟩, hys⟩⟩
        · obtain ⟨e₁, he₁, hle₁⟩ := enterArgs ass hvs _ hr
          match e₁, he₁, hle₁ with
          | .ub r₁, he₁, _ => exact ⟨.ub r₁, .inl ⟨y, he₀, .inr ⟨r₁, he₁, rfl⟩⟩, trivial⟩
          | .ok _, _, hle₁ => exact hle₁.elim
    · obtain ⟨e₀, he₀, hle⟩ := hm.enterArg as t x x' hx _ hr
      match e₀, he₀, hle with
      | .ub r₀, he₀, _ => exact ⟨.ub r₀, .inr ⟨r₀, he₀, rfl⟩, trivial⟩
      | .ok _, _, hle => exact hle.elim
  | _ :: _, [], _ :: _, h | _ :: _, _ :: _, [], h => h.elim

/-- Giving a call results that refine others, with the same slots, is
allowed by giving it those others. -/
theorem leaveResults : ∀ (ass : List (List Attr)) (slots : List (Option (DVal d)))
    {vs vs' : List (DVal d)}, vs ⊑ vs' →
    SetM.IsRefinedBy (· ⊑ ·) (Koan.leaveResults (m := SetM) ass slots vs)
      (Koan.leaveResults (m := SetM) ass slots vs')
  | [], _, _, _, h => fun _ he => by cases he; exact ⟨_, rfl, h⟩
  | _ :: _, _, [], [], _ => fun _ he => by cases he; exact ⟨_, rfl, trivial⟩
  | as :: ass, slots, ⟨t, x⟩ :: vs, ⟨t', x'⟩ :: vs', ⟨⟨htt, hx⟩, hvs⟩ => by
    cases htt
    intro e he
    simp only [Koan.leaveResults] at he ⊢
    rcases he with ⟨y', hy', he⟩ | ⟨r, hr, rfl⟩
    · obtain ⟨e₀, he₀, hle⟩ := hm.leaveResult as t (slotAt t (slots.headD none)) x x' hx _ hy'
      match e₀, he₀, hle with
      | .ub r, he₀, _ => exact ⟨.ub r, .inr ⟨r, he₀, rfl⟩, trivial⟩
      | .ok y, he₀, hy =>
        rcases he with ⟨ys', hys', he⟩ | ⟨r, hr, rfl⟩
        · cases he
          obtain ⟨e₁, he₁, hle₁⟩ := leaveResults ass slots.tail hvs _ hys'
          match e₁, he₁, hle₁ with
          | .ub r, he₁, _ => exact ⟨.ub r, .inl ⟨y, he₀, .inr ⟨r, he₁, rfl⟩⟩, trivial⟩
          | .ok ys, he₁, hys =>
            exact ⟨.ok (⟨t, y⟩ :: ys), .inl ⟨y, he₀, .inl ⟨ys, he₁, rfl⟩⟩, ⟨⟨rfl, hy⟩, hys⟩⟩
        · obtain ⟨e₁, he₁, hle₁⟩ := leaveResults ass slots.tail hvs _ hr
          match e₁, he₁, hle₁ with
          | .ub r₁, he₁, _ => exact ⟨.ub r₁, .inl ⟨y, he₀, .inr ⟨r₁, he₁, rfl⟩⟩, trivial⟩
          | .ok _, _, hle₁ => exact hle₁.elim
    · obtain ⟨e₀, he₀, hle⟩ := hm.leaveResult as t (slotAt t (slots.headD none)) x x' hx _ hr
      match e₀, he₀, hle with
      | .ub r₀, he₀, _ => exact ⟨.ub r₀, .inr ⟨r₀, he₀, rfl⟩, trivial⟩
      | .ok _, _, hle => exact hle.elim
  | _ :: _, _, [], _ :: _, h | _ :: _, _, _ :: _, [], h => h.elim

end HooksMonotone

omit [DecidableEq d.Ty] in
/-- Calls that do the default at the places of a signature are monotone
there. -/
theorem HooksMonotone.of_default (h : HooksDefault d SetM) : HooksMonotone d where
  enterArg as t x x' hx e he := by
    rw [h.enterArg] at he
    subst he
    exact ⟨.ok x, by rw [h.enterArg]; rfl, hx⟩
  leaveResult as t slot x x' hx e he := by
    rw [h.leaveResult] at he
    subst he
    exact ⟨.ok x, by rw [h.leaveResult]; rfl, hx⟩

variable [DialectCall d]

omit [DecidableEq d.Ty] [DialectSignature d] [DialectCall d] [DialectDenote d SetM] in
/-- UB at some budget allows every path. -/
theorem Allowed.of_someUB {src : Nat → ExceptT Stuck SetM (Result (List (DVal d) × Nat))}
    (h : SomeUB src) : ∀ e, Allowed src e
  | .ok (.ok (.ret _)) => .inl h
  | .ub _ => h
  | .ok (.ok .fuelExhausted) | .ok (.error _) => trivial

/-- A call of `g` on arguments that refine others is allowed by the call on
those others, when the hooks are monotone and the callee's body, on an
environment that refines another, is allowed by its body on the other. -/
theorem Allowed.callOps (hm : HooksMonotone d) {M M' : Module d} {n : Nat} {g : Func d}
    {body : List (Operation d)} {args args' : List (DVal d)} (hr : args ⊑ args')
    (ih : ∀ env env' : Env d, env.IsRefinedBy env' → ∀ e',
      (Func.runOps (m := SetM) M' n g env' body).run e' →
        Allowed (fun N => Func.runOps (m := SetM) M N g env body) e')
    {e' : Ev (Except Stuck (Result (List (DVal d) × Nat)))}
    (he' : (Func.callOps (m := SetM) M' n g args' body).run e') :
    Allowed (fun N => Func.callOps (m := SetM) M N g args body) e' := by
  have hsrc : ∀ N e, (Func.callOps (m := SetM) M N g args body).run e ↔ _ := fun N e => by
    simp only [Func.callOps, Func.callBody_setM]
    exact Iff.rfl
  simp only [Func.callOps, Func.callBody_setM] at he'
  rcases run_lift_bind.1 he' with ⟨slots, hs, he'⟩ | ⟨r, hr', rfl⟩
  · rcases run_lift_bind.1 he' with ⟨a', ha', he'⟩ | ⟨r, hr', rfl⟩
    · obtain ⟨e₀, he₀, hle⟩ := hm.enterArgs _ hr _ ha'
      match e₀, he₀, hle with
      | .ub r, he₀, _ =>
        exact Allowed.of_someUB
          ⟨0, r, (hsrc _ _).2 (run_lift_bind.2 (.inl ⟨slots, hs, run_lift_bind.2 (.inr ⟨r, he₀, rfl⟩)⟩))⟩ _
      | .ok a, he₀, ha =>
        have hall := ih _ _ (Env.isRefinedBy_bindParams g ha)
        have srcUB : ∀ N r, (Func.runOps (m := SetM) M N g (g.bindParams a) body).run (.ub r) →
            (Func.callOps (m := SetM) M N g args body).run (.ub r) := fun N r hN => by
          exact (hsrc _ _).2 (run_lift_bind.2 (.inl ⟨slots, hs, run_lift_bind.2 (.inl ⟨a, he₀,
            (run_bind _ _ _).2 (.inr (.inr ⟨r, hN, rfl⟩))⟩)⟩))
        have srcRet : ∀ N vs k e₂,
            (Func.runOps (m := SetM) M N g (g.bindParams a) body).run (.ok (.ok (.ret (vs, k)))) →
            (ExceptT.lift (leaveResults (m := SetM) g.resultAttrsAll slots vs) >>= fun ws =>
              (pure (Result.ret (ws, k)) : ExceptT Stuck SetM _)).run e₂ →
            (Func.callOps (m := SetM) M N g args body).run e₂ := fun N vs k e₂ hN h₂ => by
          exact (hsrc _ _).2 (run_lift_bind.2 (.inl ⟨slots, hs, run_lift_bind.2 (.inl ⟨a, he₀,
            (run_bind _ _ _).2 (.inl ⟨_, hN, h₂⟩)⟩)⟩))
        rcases (run_bind _ _ _).1 he' with ⟨x, hx, hk⟩ | ⟨st, _, rfl⟩ | ⟨r, hx, rfl⟩
        · match x, hx, hk with
          | .fuelExhausted, _, hk =>
            cases (run_pure _ _).1 hk
            trivial
          | .ret (vs', k'), hx, hk =>
            have hall := hall _ hx
            rcases run_lift_bind.1 hk with ⟨ws', hws', hk⟩ | ⟨r, hr', rfl⟩
            · cases (run_pure _ _).1 hk
              rcases hall with ⟨N, r, hN⟩ | ⟨N, vs, k, hN, hvs⟩
              · exact .inl ⟨N, r, srcUB N r hN⟩
              · obtain ⟨e₁, he₁, hle₁⟩ := hm.leaveResults _ slots hvs _ hws'
                match e₁, he₁, hle₁ with
                | .ub r, he₁, _ =>
                  exact .inl ⟨N, r, srcRet N _ _ _ hN (run_lift_bind.2 (.inr ⟨r, he₁, rfl⟩))⟩
                | .ok ws, he₁, hws =>
                  exact .inr ⟨N, ws, k, srcRet N _ _ _ hN (run_lift_bind.2 (.inl ⟨ws, he₁, rfl⟩)), hws⟩
            · rcases hall with ⟨N, r₀, hN⟩ | ⟨N, vs, k, hN, hvs⟩
              · exact ⟨N, r₀, srcUB N r₀ hN⟩
              · obtain ⟨e₁, he₁, hle₁⟩ := hm.leaveResults _ slots hvs _ hr'
                match e₁, he₁, hle₁ with
                | .ub r₁, he₁, _ =>
                  exact ⟨N, r₁, srcRet N _ _ _ hN (run_lift_bind.2 (.inr ⟨r₁, he₁, rfl⟩))⟩
                | .ok _, _, hle₁ => exact hle₁.elim
        · trivial
        · obtain ⟨N, r₀, hN⟩ := hall _ hx
          exact ⟨N, r₀, srcUB N r₀ hN⟩
    · obtain ⟨e₀, he₀, hle⟩ := hm.enterArgs _ hr _ hr'
      match e₀, he₀, hle with
      | .ub r₀, he₀, _ =>
        exact ⟨0, r₀, (hsrc _ _).2
          (run_lift_bind.2 (.inl ⟨slots, hs, run_lift_bind.2 (.inr ⟨r₀, he₀, rfl⟩)⟩))⟩
      | .ok _, _, hle => exact hle.elim
  · exact ⟨0, r, (hsrc _ _).2 (run_lift_bind.2 (.inr ⟨r, hr', rfl⟩))⟩

omit [DecidableEq d.Ty] [DialectSignature d] [DialectCall d] [DialectDenote d SetM] in
/-- A path allowed by one source is allowed by another that ends, at each
budget, in every way the first does. -/
theorem Allowed.imp {src src' : Nat → ExceptT Stuck SetM (Result (List (DVal d) × Nat))}
    (h : ∀ N x, (src N).run x → (src' N).run x) :
    ∀ {e}, Allowed src e → Allowed src' e
  | .ok (.ok (.ret _)), .inl ⟨N, r, hN⟩ => .inl ⟨N, r, h _ _ hN⟩
  | .ok (.ok (.ret _)), .inr ⟨N, vs, k, hN, hvs⟩ => .inr ⟨N, vs, k, h _ _ hN, hvs⟩
  | .ub _, ⟨N, r, hN⟩ => ⟨N, r, h _ _ hN⟩
  | .ok (.ok .fuelExhausted), _ | .ok (.error _), _ => trivial

/-- A tail call of `g` on arguments that refine others is allowed by the
tail call on those others, when the hooks are monotone and the callee's
body, on an environment that refines another, is allowed by its body on
the other. A tail call runs only the places of its arguments (#53's stage
3b): the source's callee receives arguments that the target's refine, or
the source hits UB. -/
theorem Allowed.tailOps (hm : HooksMonotone d) {M M' : Module d} {n : Nat} {g : Func d}
    {body : List (Operation d)} {args args' : List (DVal d)} (hr : args ⊑ args')
    (ih : ∀ env env' : Env d, env.IsRefinedBy env' → ∀ e',
      (Func.runOps (m := SetM) M' n g env' body).run e' →
        Allowed (fun N => Func.runOps (m := SetM) M N g env body) e')
    {e' : Ev (Except Stuck (Result (List (DVal d) × Nat)))}
    (he' : (Func.tailOps (m := SetM) M' n g args' body).run e') :
    Allowed (fun N => Func.tailOps (m := SetM) M N g args body) e' := by
  have hsrc : ∀ N e, (Func.tailOps (m := SetM) M N g args body).run e ↔ _ := fun N e => by
    simp only [Func.tailOps, Func.tailBody_setM]
    exact Iff.rfl
  simp only [Func.tailOps, Func.tailBody_setM] at he'
  rcases run_lift_bind.1 he' with ⟨a', ha', he'⟩ | ⟨r, hr', rfl⟩
  · obtain ⟨e₀, he₀, hle⟩ := hm.enterArgs _ hr _ ha'
    match e₀, he₀, hle with
    | .ub r, he₀, _ =>
      exact Allowed.of_someUB ⟨0, r, (hsrc _ _).2 (run_lift_bind.2 (.inr ⟨r, he₀, rfl⟩))⟩ _
    | .ok a, he₀, ha =>
      exact Allowed.imp (fun N x hN => (hsrc _ _).2 (run_lift_bind.2 (.inl ⟨a, he₀, hN⟩)))
        (ih _ _ (Env.isRefinedBy_bindParams g ha) _ he')
  · obtain ⟨e₀, he₀, hle⟩ := hm.enterArgs _ hr _ hr'
    match e₀, he₀, hle with
    | .ub r₀, he₀, _ =>
      exact ⟨0, r₀, (hsrc _ _).2 (run_lift_bind.2 (.inr ⟨r₀, he₀, rfl⟩))⟩
    | .ok _, _, hle => exact hle.elim

end Koan
