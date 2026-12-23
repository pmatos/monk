import Koan.Execution.ExternalCallPlaces
import Koan.Execution.Callback
import Koan.Execution.TraceAhead
import Koan.Execution.TraceTailsAt

/-!
# Replaying a callback at a larger budget

A larger budget replays a completed path with the same trace, memory, values and residual-budget increase. The proof follows the suspended declaration through every callback and through the program operations it executes, a marked declaration's frame included (`interactCall_up`).
-/

namespace Koan.CallInteraction

open Memory

variable {B σ α V : Type}

abbrev Budget (B σ : Type) := ExceptT Stuck (TraceM B σ)

/-- Each return and undefined instance reaches the same memory and trace at
the larger budget, with precisely the additional fuel left on each return. -/
def Up (j : Nat) (x y : Budget B σ (Result (V × Nat))) : Prop :=
  ∀ s e, x.run s e → e.Done → y.run s (e.addLeft j)

namespace Up

theorem ret (j k : Nat) (v : V) :
    Up j (pure (.ret (v,k)) : Budget B σ (Result (V × Nat))) (pure (.ret (v,k+j))) := by
  intro s e h _
  cases (TraceM.run_except_pure _ _ _).1 h
  rfl

theorem exhausted (j : Nat) (y : Budget B σ (Result (V × Nat))) : Up j (pure .fuelExhausted) y := by
  intro s e h done
  cases (TraceM.run_except_pure _ _ _).1 h
  exact done.elim

theorem stuck (j : Nat) (e : Stuck) (y : Budget B σ (Result (V × Nat))) : Up j (liftExcept (.error e)) y := by
  intro s _ h done
  cases (TraceM.run_liftExcept _ _ _).1 h
  exact done.elim

theorem bind {x : ExceptT Stuck (TraceM B σ) α} {f g : α → Budget B σ (Result (V × Nat))}
    (h : ∀ a, Up j (f a) (g a)) : Up j (x >>= f) (x >>= g) := by
  intro s e path done
  apply (TraceM.run_except_bind _ _ _ _).2
  rcases (TraceM.run_except_bind _ _ _ _).1 path with ⟨a,t,s',e',hx,hf,rfl⟩ | ⟨er,t,s',_,rfl⟩ | ⟨r,t,hx,rfl⟩
  · exact .inl ⟨a,t,s',_,hx,h _ _ _ hf done.of_after,TraceEnd.addLeft_after _ _ _⟩
  · exact done.elim
  · exact .inr (.inr ⟨r,t,hx,rfl⟩)

theorem bindResult {x y : Budget B σ (Result (α × Nat))} {f g : Result (α × Nat) → Budget B σ (Result (V × Nat))}
    (h : Up j x y) (ret : ∀ v k, Up j (f (.ret (v,k))) (g (.ret (v,k+j))))
    (exh : f .fuelExhausted = pure .fuelExhausted) : Up j (x >>= f) (y >>= g) := by
  intro s e path done
  apply (TraceM.run_except_bind _ _ _ _).2
  rcases (TraceM.run_except_bind _ _ _ _).1 path with ⟨a,t,s',e',hx,hf,rfl⟩ | ⟨_,_,_,_,rfl⟩ | ⟨r,t,hx,rfl⟩
  · rcases a with ⟨v,k⟩ | _
    · exact .inl ⟨.ret (v,k+j),t,s',_,h _ _ hx trivial,ret _ _ _ _ hf done.of_after,TraceEnd.addLeft_after _ _ _⟩
    · rw [exh] at hf
      cases (TraceM.run_except_pure _ _ _).1 hf
      exact done.of_after.elim
  · exact done.elim
  · exact .inr (.inr ⟨r,t,h _ _ hx trivial,rfl⟩)

variable {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem]

theorem frame {x y : Budget B (TraceState Mem unit) (Result (V × Nat))} (h : Up j x y) : Up j (inFrame x) (inFrame y) := by
  intro s e path done
  obtain ⟨er,hr,rfl⟩ := (TraceM.run_inFrame _ _ _).1 path
  exact (TraceM.run_inFrame _ _ _).2 ⟨_, h _ _ hr done.of_exit, TraceEnd.addLeft_exit _ _⟩

theorem tail {x y : Budget B (TraceState Mem unit) (Result (V × Nat))} (h : Up j x y) : Up j (inTail x) (inTail y) := by
  intro s e path done
  exact (TraceM.run_inTail _ _ _).2 (h _ _ ((TraceM.run_inTail _ _ _).1 path) done)

theorem callWith {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d]
    [DialectDenote d (TraceM B (TraceState Mem unit))]
    {run run' : Func d → Env d → List (Operation d) →
      Budget B (TraceState Mem unit) (Result (List (DVal d) × Nat))}
    {g : Func d} {args : List (DVal d)} (h : ∀ g env os, Up j (run g env os) (run' g env os)) :
    Up j (Func.callWith run g args) (Func.callWith run' g args) := by
  rw [Func.callWith, Func.callWith]
  refine bind fun ⟨_, _⟩ => ?_
  dsimp only
  rw [Func.callBody, Func.callBody]
  exact bind fun _ => frame (bind fun _ => bindResult (h _ _ _) (fun _ _ => bind fun _ => ret _ _ _) rfl)

theorem tailBody {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d]
    [DialectDenote d (TraceM B (TraceState Mem unit))]
    {run run' : Func d → Env d → List (Operation d) →
      Budget B (TraceState Mem unit) (Result (List (DVal d) × Nat))}
    {g : Func d} {args : List (DVal d)} {body : List (Operation d)}
    (h : ∀ g env os, Up j (run g env os) (run' g env os)) :
    Up j (Func.tailBody run g args body) (Func.tailBody run' g args body) := by
  rw [Func.tailBody, Func.tailBody]
  exact tail (bind fun _ => h _ _ _)

end Up

variable {d : Dialect} [TyDenote d.Ty]

theorem exchange_up (j : Nat) (respond : CallBoundary d → TraceM B σ (CallResponse d))
    (enter : Nat → Func d → List (DVal d) → BodyResult d (TraceM B σ)) (limit : Nat)
    (ent : ∀ k, k ≤ limit → ∀ f vs, Up j (enter k f vs) (enter (k+j) f vs)) :
    ∀ n, n ≤ limit → ∀ phase, Up j
      (exchange respond n (fun k _ => enter k) n (Nat.le_refl _) phase)
      (exchange respond (n+j) (fun k _ => enter k) (n+j) (Nat.le_refl _) phase) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn phase
    rw [exchange.eq_def, exchange.eq_def (bound := n+j)]
    apply Up.bind
    intro request
    cases request with
    | finish vs => exact Up.ret _ _ _
    | invoke target args =>
      apply Up.bindResult (ent _ hn _ _)
      · intro vals k
        cases n with
        | zero => exact Up.exhausted _ _
        | succ prev =>
          dsimp only
          split
          · omega
          · rename_i n eq
            have heq : n = prev + j := by omega
            subst n
            rw [exchange_bound, exchange_bound (bound := prev+1+j), Nat.add_min_add_right]
            exact ih (min k prev) (by omega) (by omega) _
      · rfl

end Koan.CallInteraction

namespace Koan.CallInteraction

open Memory

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  {Mem B : Type} {unit : Mem → Nat} [DecidableEq Mem]
  [DialectDenote d (TraceM B (TraceState Mem unit))]

omit [DialectCall d] in
/-- An interactive call keeps its paths at a larger budget when the world's
rule does: a marked declaration's frame runs the same slots, copies and
results around it, at either budget. -/
theorem interactCall_up {j : Nat}
    {apply : Module d → Name → List d.Ty → List (DVal d) → List d.Ty → (fuel : Nat) →
      ((k : Nat) → k ≤ fuel → Func d → List (DVal d) → BodyResult d (TraceM B (TraceState Mem unit))) →
      BodyResult d (TraceM B (TraceState Mem unit))}
    {M : Module d} {name : Name} {ts : List d.Ty} {args : List (DVal d)} {rs : List d.Ty}
    {site : List (List Attr)}
    {n n' : Nat}
    {enter : (k : Nat) → k ≤ n → Func d → List (DVal d) → BodyResult d (TraceM B (TraceState Mem unit))}
    {enter' : (k : Nat) → k ≤ n' → Func d → List (DVal d) →
      BodyResult d (TraceM B (TraceState Mem unit))}
    (h : ∀ name args rs, Up j (apply M name ts args rs n enter) (apply M name ts args rs n' enter')) :
    Up j (CallInteraction.interactCall apply M name ts args rs site n enter)
      (CallInteraction.interactCall apply M name ts args rs site n' enter') := by
  unfold CallInteraction.interactCall
  split
  · next e _ =>
    unfold Func.extCallAwait
    split
    · refine Up.bind fun slots => Up.frame (Up.bind fun args' => Up.bindResult (h _ _ _) ?_ rfl)
      intro vs k
      dsimp only
      split
      · exact Up.bind fun _ => Up.ret _ _ _
      · exact Up.stuck _ _ _
    · exact h _ _ _
  · exact h _ _ _

theorem runOps_up (j : Nat) (respond : Respond d (TraceM B (TraceState Mem unit))) (mod : Module d)
    (fuel : Nat) :
    ∀ f env os, Up j (Func.runOps (protocol := .ofResponses respond) mod fuel f env os)
      (Func.runOps (protocol := .ofResponses respond) mod (fuel+j) f env os) := by
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro f env os
    match fuel, os with
    | 0, _ => rw [Func.runOps]; exact Up.exhausted _ _
    | n+1, [] => rw [Func.runOps]; exact Up.stuck _ _ _
    | n+1, o :: os =>
      have descend (a b : Nat) (ha : a ≤ n) (hb : b = a+j) (g : Func d) (env : Env d) (ops : List (Operation d)) :
          Up j (Func.runOps (protocol := .ofResponses respond) mod a g env ops)
            (Func.runOps (protocol := .ofResponses respond) mod b g env ops) := by
        subst b
        exact ih a (by omega) _ _ _
      have ext (m m' : Nat) (hm : m ≤ n) (equal : m' = m+j) (g : Name) (ts rs : List d.Ty) (phase : CallBoundary d) :
          let enter := fun k (target : Func d) vs =>
            Func.callWith (fun g env os => Func.runOps (protocol := .ofResponses respond) mod k g env os)
              target vs
          Up j (exchange (respond mod g ts rs) m (fun k _ => enter k) m (Nat.le_refl _) phase)
            (exchange (respond mod g ts rs) m' (fun k _ => enter k) m' (Nat.le_refl _) phase) := by
        dsimp only
        rw [equal]
        apply exchange_up j _ _ m (fun k hk target vs => ?_) m (by omega)
        exact Up.callWith fun _ _ _ => ih k (by omega) _ _ _
      rw [show n + 1 + j = (n+j)+1 by omega]
      conv => arg 2; rw [Func.runOps]
      conv => arg 3; rw [Func.runOps]
      simp only [ofResponses]
      all_goals repeat' first
        | apply Up.exhausted
        | apply Up.stuck
        | apply Up.ret
        | (apply Up.callWith; intro _ _ _)
        | (apply Up.tailBody; intro _ _ _)
        | apply Up.bind; intro _
        | apply Up.bindResult; rotate_left; intro _ _; rotate_left; rfl; rotate_left
        | apply frame_up <;> omega
        | (apply interactCall_up; intro _ _ _; apply ext <;> omega)
        | apply ext <;> omega
        | apply descend <;> omega
        | exfalso; omega
        | exact ih _ (by omega) _ _ _
        | simp only [Nat.add_min_add_right]
        | split
end Koan.CallInteraction
