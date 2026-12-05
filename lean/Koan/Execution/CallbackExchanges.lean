import Koan.Execution.CallbackBudget
import Koan.Execution.TraceBlackBox

/-!
# Matching completed declaration exchanges

A declaration can fault, finish, enter a callback that faults, or resume after a callback returns. Matching the selected return allows the two programs to spend different amounts of fuel. An earlier source fault refines a target trace that extends its prefix.
-/

namespace Koan.CallInteraction

variable {B σ : Type} {d : Dialect} [TyDenote d.Ty]

abbrev CompletedEnd (d : Dialect) [TyDenote d.Ty] (B σ : Type) :=
  TraceEnd B σ (Except Stuck (Result (List (DVal d) × Nat)))

abbrev AtExchange (respond : CallBoundary d → TraceM B σ (CallResponse d))
    (enter : Nat → Func d → List (DVal d) → BodyResult d (TraceM B σ))
    (fuel : Nat) (phase : CallBoundary d) : BodyResult d (TraceM B σ) :=
  exchange respond fuel (fun k _ => enter k) fuel (Nat.le_refl _) phase

/-- A completed path at a suspended external call either sees a failing
world response, an immediate return, UB from a real callback body, or a
callback return followed by a completed path of the resumed declaration. -/
inductive Completed (respond : CallBoundary d → TraceM B σ (CallResponse d))
    (enter : Nat → Func d → List (DVal d) → BodyResult d (TraceM B σ))
    (phase : CallBoundary d) (s : σ) : Nat → CompletedEnd d B σ → Prop where
  | fault {n reason trace} : respond phase s (.error (reason,trace)) →
      Completed respond enter phase s n (.error (reason,trace))
  | finish {n vs t after} : respond phase s (.ok (.finish vs,t,after)) →
      Completed respond enter phase s n (.ok (.ok (.ret (vs,n)),t,after))
  | bodyUB {n target args t before reason u} : respond phase s (.ok (.invoke target args,t,before)) →
      (enter n target args).run before (.error (reason,u)) →
      Completed respond enter phase s n (.error (reason,t++u))
  | resume {n target args t before vs k u after out} : respond phase s (.ok (.invoke target args,t,before)) →
      (enter (n+1) target args).run before (.ok (.ok (.ret (vs,k)),u,after)) →
      (AtExchange respond enter (min k n) (.returned vs)).run after out →
      Completed respond enter phase s (n+1) ((out.after u).after t)

variable (respond : CallBoundary d → TraceM B σ (CallResponse d))
  (enter : Nat → Func d → List (DVal d) → BodyResult d (TraceM B σ))

theorem completed_iff {n : Nat} {phase : CallBoundary d} {s : σ} {out : CompletedEnd d B σ} (done : out.Done) :
    (AtExchange respond enter n phase).run s out ↔ Completed respond enter phase s n out := by
  constructor
  · intro path
    rw [AtExchange,exchange] at path
    rcases (TraceM.run_lift_bind _ _ _ _).1 path with ⟨how,t,s₁,body,ans,hb,rfl⟩ | ⟨_,_,ans,rfl⟩
    · cases how with
      | finish vs =>
        cases (TraceM.run_except_pure _ _ _).1 hb
        simpa [TraceEnd.after] using Completed.finish (enter := enter) (n := n) ans
      | invoke f vs =>
        rcases (TraceM.run_except_bind _ _ _ _).1 hb with ⟨r,u,s₂,z,en,hr,rfl⟩ | ⟨_,_,_,_,rfl⟩ | ⟨_,_,en,rfl⟩
        · rcases r with ⟨vals,k⟩ | _
          · cases n with
            | zero =>
              cases (TraceM.run_except_pure _ _ _).1 hr
              exact done.of_after.of_after.elim
            | succ n =>
              dsimp only at hr
              rw [exchange_bound] at hr
              exact .resume ans en hr
          · cases (TraceM.run_except_pure _ _ _).1 hr
            exact done.of_after.of_after.elim
        · exact done.of_after.elim
        · exact .bodyUB ans en
    · exact .fault ans
  · intro path
    cases path with
    | fault h =>
      rw [AtExchange,exchange]
      exact (TraceM.run_lift_bind _ _ _ _).2 (.inr ⟨_,_,h,rfl⟩)
    | finish h =>
      rw [AtExchange,exchange]
      exact (TraceM.run_lift_bind _ _ _ _).2 (.inl ⟨_,_,_,_,h,rfl,by simp [TraceEnd.after]⟩)
    | bodyUB h en =>
      rw [AtExchange,exchange]
      exact (TraceM.run_lift_bind _ _ _ _).2 (.inl ⟨_,_,_,_,h,(TraceM.run_except_bind _ _ _ _).2 (.inr (.inr ⟨_,_,en,rfl⟩)),rfl⟩)
    | resume h en hr =>
      rw [AtExchange,exchange]
      refine (TraceM.run_lift_bind _ _ _ _).2 (.inl ⟨_,_,_,_,h,?_,rfl⟩)
      apply (TraceM.run_except_bind _ _ _ _).2
      refine .inl ⟨_,_,_,_,en,?_,rfl⟩
      dsimp only
      rw [exchange_bound]
      exact hr

end Koan.CallInteraction

namespace Koan.CallInteraction

open Memory

theorem _root_.Koan.TraceEnd.Done.after {B σ V : Type} (t : List B) :
    ∀ {e : TraceEnd B σ (Except Stuck (Result (V × Nat)))}, e.Done → (e.after t).Done
  | .error _, _ | .ok (.ok (.ret _), _, _), _ => trivial

variable {A Mem : Type} {unit : Mem → Nat} [DecidableEq Mem] [HRefinement A A]
  {d : Dialect} [TyDenote d.Ty] [TyRefinement d.Ty]

abbrev Response (d : Dialect) [TyDenote d.Ty] (A Mem : Type) (unit : Mem → Nat) :=
  CallBoundary d → TraceM (Step A) (TraceState Mem unit) (CallResponse d)

abbrev Body (d : Dialect) [TyDenote d.Ty] (A Mem : Type) (unit : Mem → Nat) :=
  Nat → Func d → List (DVal d) → BodyResult d (TraceM (Step A) (TraceState Mem unit))

variable {resp : Response d A Mem unit} {enter : Body d A Mem unit}

def ExchangeRuns (resp : Response d A Mem unit) (enter : Body d A Mem unit)
    (phase : CallBoundary d) (s : TraceState Mem unit) :=
  fun fuel => (AtExchange resp enter fuel phase).run s

/-- Compose two independently chosen budgets, one that returns a
callback and one that allows the rest of the suspended declaration.
A target need not spend as many steps as its refining source. -/
theorem TAllowed.resume {phase : CallBoundary d} {initial before after : TraceState Mem unit}
    {f : Func d} {args vs : List (DVal d)} {t u t' u' : List (Step A)} {N k : Nat}
    (raised : ∀ j n f vs, Up j (enter n f vs) (enter (n+j) f vs))
    (invoke : resp phase initial (.ok (.invoke f args,t,before)))
    (returned : (enter N f args).run before (.ok (.ok (.ret (vs,k)),u,after)))
    (tr : Step.actsOf t ⊑ Step.actsOf t') (ur : Step.actsOf u ⊑ Step.actsOf u')
    {e' : CompletedEnd d (Step A) (TraceState Mem unit)} (rest : TAllowed (ExchangeRuns resp enter (.returned vs) after) e') :
    TAllowed (ExchangeRuns resp enter phase initial) ((e'.after u').after t') := by
  rw [TraceEnd.after_after]
  apply TAllowed.of_step (N₀ := N) (k := min (k+1) N) (t := t++u) (t' := t'++u') _ _ rest
  · rw [Step.actsOf_append,Step.actsOf_append]
    exact List.IsRefinedBy.append tr ur
  · intro W x done hx
    let extra := min (k+1) N
    have left := raised (W+1) N f args before _ returned (by trivial)
    have rr := exchange_up (B := Step A) extra resp enter W
      (fun m _ g vals => raised _ m g vals) W (Nat.le_refl _) (.returned vs) after x hx done
    have hbudget : min (k+(W+1)) (N+W) = W+extra := by dsimp [extra]; omega
    rw [← hbudget] at rr
    have body : (enter (N+W+1) f args).run before (.ok (.ok (.ret (vs,k+(W+1))),u,after)) := by
      simpa only [TraceEnd.addLeft, Nat.add_assoc] using left
    rw [← TraceEnd.after_after]
    apply (completed_iff resp enter (((done.addLeft _).after u).after t)).2
    exact .resume invoke body rr

end Koan.CallInteraction

namespace Koan.CallInteraction

open Memory

variable {A Mem : Type} {unit : Mem → Nat} [DecidableEq Mem] [HRefinement A A]
  {d : Dialect} [TyDenote d.Ty] [TyRefinement d.Ty]

abbrev Gate (d : Dialect) [TyDenote d.Ty] (Mem : Type) (unit : Mem → Nat) :=
  CallBoundary d → TraceState Mem unit → CallBoundary d → TraceState Mem unit → Prop

abbrev Reach (d : Dialect) [TyDenote d.Ty] (Mem : Type) (unit : Mem → Nat) :=
  Func d → List (DVal d) → TraceState Mem unit → TraceState Mem unit → Prop

/-- At the chosen pair of guarded phases the world makes the same transfer.
A returned body or a second transfer again belongs to this invocation.
The entry condition applies only to actual selected callbacks. -/
structure Matches (rename : Func d → Func d) (reach : Reach d Mem unit)
    (src tgt : Paths (TraceEnd (Step A) (TraceState Mem unit) (CallResponse d))) : Prop where
  fault : ∀ {why t'}, tgt (.error (why,t')) → ∃ t, src (.error (why,t)) ∧ Step.actsOf t ⊑ Step.actsOf t'
  finish : ∀ {vs t' s'}, tgt (.ok (.finish vs,t',s')) →
    ∃ t s, src (.ok (.finish vs,t,s)) ∧ Step.actsOf t ⊑ Step.actsOf t' ∧ s ⊑ s'
  invoke : ∀ {g' vs t' s'}, tgt (.ok (.invoke g' vs,t',s')) →
    ∃ g t s, rename g = g' ∧ src (.ok (.invoke g vs,t,s)) ∧ Step.actsOf t ⊑ Step.actsOf t' ∧ reach g vs s s'

def ReturnChoice (enter : Body d A Mem unit) (g : Func d) (args : List (DVal d)) (start : TraceState Mem unit)
    (vs' : List (DVal d)) (u' : List (Step A)) (s' : TraceState Mem unit)
    (condition : List (DVal d) → TraceState Mem unit → Prop) : Prop :=
  ∃ N vs k u s, (enter N g args).run start (.ok (.ok (.ret (vs,k)),u,s)) ∧ vs ⊑ vs' ∧
    Step.actsOf u ⊑ Step.actsOf u' ∧ s ⊑ s' ∧ condition vs s

/-- Select a source return that agrees on exposed handles if a refining
return exists. The guard does not demand that all outcomes of an earlier
freeze or all refining returns give that agreement. -/
def ReturnGuard (rename : Func d → Func d) (reach : Reach d Mem unit) (gate : Gate d Mem unit)
    (es et : Body d A Mem unit) : Prop :=
  ∀ g args s t, reach g args s t → ∀ n vs' k' u' t',
    (et n (rename g) args).run t (.ok (.ok (.ret (vs',k')),u',t')) →
    ReturnChoice es g args s vs' u' t' (fun _ _ => True) →
    ReturnChoice es g args s vs' u' t' (fun vs after => gate (.returned vs) after (.returned vs') t')

variable {rs rt : Response d A Mem unit} {es et : Body d A Mem unit}

omit [DecidableEq Mem] [TyRefinement d.Ty] in
theorem someUB_of_body {phase : CallBoundary d} {initial before : TraceState Mem unit}
    {f : Func d} {args : List (DVal d)} {t t' u' : List (Step A)}
    (inv : rs phase initial (.ok (.invoke f args,t,before))) (hr : Step.actsOf t ⊑ Step.actsOf t')
    (ub : TSomeUB (fun m => (es m f args).run before) u') :
    TSomeUB (ExchangeRuns rs es phase initial) (t'++u') := by
  obtain ⟨n,why,u,path,pre⟩ := ub
  refine ⟨n,why,t++u,(completed_iff rs es (by trivial)).2 (.bodyUB inv path), ?_⟩
  rw [Step.actsOf_append,Step.actsOf_append]
  exact pre.append_left hr

/-- Every completed target exchange is allowed at some source budget.
Earlier UB is retained and a completed callback may use any amount of
fuel independent of the target. Repeated callbacks select a source
return at every reached world boundary. -/
theorem exchange_allowed (rename : Func d → Func d) (reach : Reach d Mem unit) (gate : Gate d Mem unit)
    (refl : ∀ vs : List (DVal d), vs ⊑ vs)
    (raised : ∀ j n f vs, Up j (es n f vs) (es (n+j) f vs))
    (responses : ∀ p s p' t, gate p s p' t → Matches rename reach (rs p s) (rt p' t))
    (ceiling : Nat) (bodies : ∀ g args s t, reach g args s t → ∀ n, n ≤ ceiling → ∀ e', (et n (rename g) args).run t e' →
      TAllowed (fun m => (es m g args).run s) e')
    (guarded : ReturnGuard rename reach gate es et) (n : Nat) :
    ∀ (_ : n ≤ ceiling) p s p' t, gate p s p' t → ∀ out, (AtExchange rt et n p').run t out →
      TAllowed (ExchangeRuns rs es p s) out := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro within p s p' t gateAt out path
    by_cases done : out.Done
    · have pair := responses p s p' t gateAt
      cases (completed_iff rt et done).1 path with
      | fault target =>
        obtain ⟨u,src,refines⟩ := pair.fault target
        exact ⟨0,_,u,(completed_iff rs es (by trivial)).2 (.fault src),_,refines,List.prefix_refl _⟩
      | finish target =>
        obtain ⟨u,after,src,refines,hs⟩ := pair.finish target
        exact .inr ⟨0,_,0,u,after,(completed_iff rs es (by trivial)).2 (.finish src),refl _,refines,hs⟩
      | bodyUB target cb =>
        obtain ⟨g,u,before,rfl,inv,hr,hit⟩ := pair.invoke target
        exact someUB_of_body inv hr (bodies _ _ _ _ hit _ within _ cb)
      | @resume n g' args t' before' vals k' u' after' rest target cb next =>
        obtain ⟨g,u,before,rfl,inv,hr,hit⟩ := pair.invoke target
        rcases bodies _ _ _ _ hit _ within _ cb with ub | ⟨N,vs,k,v,after,ret,hvs,hv,hs⟩
        · apply TAllowed.of_someUB
          obtain ⟨m,why,ut,early,pre⟩ := someUB_of_body inv hr ub
          refine ⟨m,why,ut,early,?_⟩
          rw [TraceEnd.trace_after,TraceEnd.trace_after,← List.append_assoc,Step.actsOf_append]
          exact pre.append_right _
        · obtain ⟨m,out,l,tr,last,hbody,_,hren,_,afterGate⟩ :=
            guarded _ _ _ _ hit _ _ _ _ _ cb ⟨N,vs,k,v,after,ret,hvs,hv,hs,trivial⟩
          apply TAllowed.resume raised inv hbody hr hren
          exact ih (min k' n) (by omega) (by omega) _ _ _ _ afterGate _ next
    · rcases out with ⟨_,_⟩ | ⟨(_ | (⟨_,_⟩ | _)),_,_⟩ <;> first | trivial | exact (done trivial).elim

end Koan.CallInteraction
