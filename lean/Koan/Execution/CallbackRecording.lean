import Koan.Execution.ExternalCallPlaces
import Koan.Execution.CallbackNesting
import Koan.Execution.TraceStepWays
import Koan.Execution.CallbackRuns
import Koan.Execution.CallRelation

/-!
# Recording callback phases through a program

The record keeps the depth of pending callback returns. Ordinary instructions leave that depth unchanged. A declaration enters a requested body and records its result when it returns. A marked declaration's frame adds only its hooks, which keep the depth (`Tracks.interactCall`). A fault or exhaustion leaves every active callback visible at the end of the recorded prefix.
-/

namespace Koan.CallbackTrace

open Memory

variable {E A R T σ α β : Type}

abbrev RecordedM (E A R T σ : Type) := ExceptT Stuck (TraceM (Phase E A R T) σ)

def Post (p : α → Nat → Prop) (n : Nat) : TraceEnd (Phase E A R T) σ (Except Stuck α) → Prop
  | .ok (.ok a,_,_) => p a n
  | .ok (.error _,_,_) | .error _ => True

def Tracks (n : Nat) (p : α → Nat → Prop) (x : RecordedM E A R T σ α) : Prop :=
  ∀ rev, Recorded n rev → ∀ s e, x.run s e → ∃ k, Recorded k (e.trace.reverse ++ rev) ∧ Post p k e

theorem post_after (p : α → Nat → Prop) (k : Nat) (t : List (Phase E A R T))
    (e : TraceEnd (Phase E A R T) σ (Except Stuck α)) : Post p k (e.after t) = Post p k e := by
  rcases e with _ | ⟨(_|_),_,_⟩ <;> rfl

namespace Tracks

theorem pure (a : α) (h : p a n) : Tracks n p (Pure.pure a : RecordedM E A R T σ α) := by
  intro rev history s e path
  cases (TraceM.run_except_pure _ _ _).1 path
  exact ⟨n,history,h⟩

theorem liftExcept (x : Except Stuck α) : Tracks n (fun _ z => z=n) (_root_.liftExcept x : RecordedM E A R T σ α) := by
  intro rev history s e path
  cases (TraceM.run_liftExcept _ _ _).1 path
  cases x <;> exact ⟨n,history,by first | rfl | trivial⟩

theorem bind {x : RecordedM E A R T σ α} {f : α → RecordedM E A R T σ β}
    (hx : Tracks n p x) (hg : ∀ a z, p a z → Tracks z q (f a)) : Tracks n q (x >>= f) := by
  intro rev history s e path
  rcases (TraceM.run_except_bind _ _ _ _).1 path with ⟨a,t,s',e',hp,hf,rfl⟩ | ⟨er,t,s',hp,rfl⟩ | ⟨why,t,hp,rfl⟩
  · obtain ⟨z,hz,hp'⟩ := hx rev history _ _ hp
    obtain ⟨k,hk,hp''⟩ := hg a z hp' _ hz _ _ hf
    refine ⟨k, ?_, ?_⟩
    · change Recorded k (e'.trace.reverse ++ (t.reverse ++ rev)) at hk
      simpa only [TraceEnd.trace_after,List.reverse_append,List.append_assoc] using hk
    · rw [post_after]; exact hp''
  · obtain ⟨z,ok,_⟩ := hx rev history _ _ hp
    exact ⟨z,ok,trivial⟩
  · obtain ⟨z,ok,_⟩ := hx rev history _ _ hp
    exact ⟨z,ok,trivial⟩

theorem bindSame {x : RecordedM E A R T σ α} {f : α → RecordedM E A R T σ β}
    (hx : Tracks n (fun _ z => z=n) x) (hg : ∀ a, Tracks n q (f a)) : Tracks n q (x >>= f) :=
  bind hx fun a _ h => h ▸ hg a

variable {N : Type} {units : N → Nat} [DecidableEq N]

theorem frame {x : RecordedM E A R T (TraceState N units) α} (hx : Tracks n p x) : Tracks n p (inFrame x) := by
  intro rev history s e path
  obtain ⟨out,h,rfl⟩ := (TraceM.run_inFrame _ _ _).1 path
  obtain ⟨z,hz,ok⟩ := hx rev history _ _ h
  rcases out with _ | ⟨(_|_),_,_⟩ <;> exact ⟨z,hz,ok⟩

theorem tail {x : RecordedM E A R T (TraceState N units) α} (hx : Tracks n p x) : Tracks n p (inTail x) := by
  intro rev history s e path
  exact hx rev history _ _ ((TraceM.run_inTail _ _ _).1 path)

end Tracks

def returnedAt (n : Nat) : Result α → Nat → Prop
  | .ret _, k => k=n
  | .fuelExhausted, _ => True

theorem Tracks.bindResult {x : RecordedM E A R T σ (Result α)} {f : Result α → RecordedM E A R T σ β}
    (hx : Tracks n (returnedAt base) x) (hret : ∀ v, Tracks base p (f (.ret v)))
    (hex : ∀ z, Tracks z p (f .fuelExhausted)) : Tracks n p (x >>= f) :=
  hx.bind fun | .ret a, _, h => h ▸ hret a | .fuelExhausted, z, _ => hex z

/-- A computation leaves the depth of the pending callbacks as it is. -/
def Keeps (x : TraceM (Phase E A R T) σ α) : Prop :=
  ∀ n, Tracks n (fun _ z => z = n) (ExceptT.lift x : RecordedM E A R T σ α)

theorem Keeps.bindRelation : BindRelation (m := TraceM (Phase E A R T) σ)
    (n := TraceM (Phase E A R T) σ) fun x _ => Keeps x where
  pure a n := by rw [ExceptT.lift_pure]; exact Tracks.pure _ rfl
  bind hx hf n := by rw [ExceptT.lift_bind]; exact Tracks.bindSame (hx n) fun a => hf a n

/-- What a call does at each place of a signature leaves the depth of the
pending callbacks as it is. -/
abbrev HooksKeep (d : Dialect) [TyDenote d.Ty] [DialectSignature d]
    [DialectDenote d (TraceM (Phase E A R T) σ)] : Prop :=
  HooksRelated d (m := TraceM (Phase E A R T) σ) (n := TraceM (Phase E A R T) σ) fun x _ => Keeps x

theorem Tracks.callWith {N : Type} {units : N → Nat} [DecidableEq N] {d : Dialect} [TyDenote d.Ty]
    [DecidableEq d.Ty] [DialectSignature d]
    [DialectDenote d (TraceM (Phase E A R T) (TraceState N units))]
    (hooks : HooksKeep (E := E) (A := A) (R := R) (T := T) (σ := TraceState N units) d) {n base : Nat}
    {run : Func d → Env d → List (Operation d) →
      RecordedM E A R T (TraceState N units) (Result (List (DVal d) × Nat))}
    {g : Func d} {args : List (DVal d)} (h : ∀ g env os, Tracks n (returnedAt base) (run g env os)) :
    Tracks n (returnedAt base) (Func.callWith run g args) := by
  rw [Func.callWith]
  refine bindSame (Tracks.liftExcept _) fun ⟨_, _⟩ => ?_
  dsimp only
  rw [Func.callBody]
  refine bindSame (hooks.resultSlots Keeps.bindRelation _ _ n) fun _ => frame ?_
  refine bindSame (hooks.enterArgs Keeps.bindRelation _ _ n) fun _ => bindResult (h _ _ _) ?_ ?_
  · rintro ⟨vs, k⟩
    exact bindSame (hooks.leaveResults Keeps.bindRelation _ _ _ base) fun _ => Tracks.pure _ rfl
  · exact fun _ => Tracks.pure _ trivial

theorem Tracks.tailBody {N : Type} {units : N → Nat} [DecidableEq N] {d : Dialect} [TyDenote d.Ty]
    [DecidableEq d.Ty] [DialectSignature d]
    [DialectDenote d (TraceM (Phase E A R T) (TraceState N units))]
    (hooks : HooksKeep (E := E) (A := A) (R := R) (T := T) (σ := TraceState N units) d) {n : Nat}
    {p : Result (List (DVal d) × Nat) → Nat → Prop}
    {run : Func d → Env d → List (Operation d) →
      RecordedM E A R T (TraceState N units) (Result (List (DVal d) × Nat))}
    {g : Func d} {args : List (DVal d)} {body : List (Operation d)}
    (h : ∀ g env os, Tracks n p (run g env os)) :
    Tracks n p (Func.tailBody run g args body) := by
  rw [Func.tailBody]
  exact tail (bindSame (hooks.enterArgs Keeps.bindRelation _ _ n) fun _ => h _ _ _)

end Koan.CallbackTrace

namespace Koan.CallbackWorld

open Memory CallbackTrace

variable {d : Dialect} [TyDenote d.Ty] {E A N σ α : Type} {w : N → Nat}

theorem ordinary_recorded (acts : List (Act E A)) {n : Nat} {rev : List (Phases d E A)} (history : Recorded n rev) :
    Recorded n ((acts.map (fun a => (⟨.inl a.event,.inl a.answer⟩ : Phases d E A))).reverse ++ rev) := by
  induction acts generalizing rev with
  | nil => exact history
  | cons a rest ih =>
    let lifted : Phases d E A := ⟨.inl a.event,.inl a.answer⟩
    have next : Recorded n (lifted :: rev) := Recorded.next (n := n) lifted history
    simpa [List.reverse_cons,List.append_assoc,lifted] using ih next

theorem tracks_ordinary (n : Nat) (op : TraceM (Act E A) σ α) :
    Tracks n (fun _ z => z=n) (ExceptT.lift (TraceM.mapActs (fun a => [(⟨.inl a.event,.inl a.answer⟩ : Phases d E A)]) op) : RecordedM E A (Request d) (Returned d) σ α) := by
  intro rev history s e path
  rcases (TraceM.run_lift _ _ _).1 path with ⟨v,t,s',⟨raw,h,he⟩,rfl⟩ | ⟨why,t,⟨raw,h,he⟩,rfl⟩
  · rcases raw with _ | ⟨a,u,after⟩
    · cases he
    cases he
    refine ⟨n,?_,rfl⟩
    simpa only [TraceEnd.trace,← List.map_eq_flatMap] using ordinary_recorded u history
  · rcases raw with ⟨reason,u⟩ | _
    · cases he
      refine ⟨n,?_,trivial⟩
      simpa only [TraceEnd.trace,← List.map_eq_flatMap] using ordinary_recorded u history
    · cases he

variable [DecidableEq N] [DecidableEq d.Ty] [TyRefinement d.Ty] [TyPointers d.Ty] [DialectValidation d]

theorem tracks_response (base : Nat) (surface : Surface d E A) (access : Permissions d) (names : Nat → N)
    (mod : Module d) (g : Name) (ts rs : List d.Ty) (phase : CallBoundary d) :
    Tracks (base + phase.depth) (fun how z => z = base + transferDepth (.ok how))
      (ExceptT.lift (respond (w := w) surface access names mod g ts rs phase) : RecordedM E A (Request d) (Returned d) (TraceState N w) (CallResponse d)) := by
  intro rev history s e path
  rcases (TraceM.run_lift _ _ _).1 path with ⟨next,t,after,⟨choice,r,h,he⟩,rfl⟩ | ⟨why,t,⟨choice,r,h,he⟩,rfl⟩
  · obtain ⟨ev,ans⟩ := step_depth h
    have seen := Recorded.next (n := base) r.act (ev ▸ history)
    cases ht : r.transfer <;> simp only [ht] at he
    · cases he
    cases he
    exact ⟨_,seen, by simp only [Post,ans,ht]⟩
  · obtain ⟨ev,ans⟩ := step_depth h
    have seen := Recorded.next (n := base) r.act (ev ▸ history)
    cases ht : r.transfer <;> simp only [ht] at he
    · cases he
      exact ⟨_,seen,trivial⟩
    · cases he

end Koan.CallbackWorld

namespace Koan.CallInteraction

open CallbackTrace Memory

variable {d : Dialect} [TyDenote d.Ty] {E A N σ : Type} {w : N → Nat}

abbrev PublicM (d : Dialect) [TyDenote d.Ty] (E A σ : Type) := TraceM (CallbackWorld.Phases d E A) σ

theorem exchange_tracks (resp : CallBoundary d → PublicM d E A σ (CallResponse d))
    (base : Nat) (hr : ∀ phase, Tracks (base+phase.depth) (fun how z => z=base+CallbackWorld.transferDepth (.ok how)) (ExceptT.lift (resp phase)))
    (bound : Nat) (enter : (k : Nat) → k ≤ bound → Func d → List (DVal d) → BodyResult d (PublicM d E A σ))
    (he : ∀ k h g vs, Tracks (base+1) (returnedAt (base+1)) (enter k h g vs)) :
    ∀ n hn phase, Tracks (base+phase.depth) (returnedAt base) (exchange resp bound enter n hn phase) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn phase
    rw [exchange]
    apply Tracks.bind (hr phase)
    intro how z eq
    subst z
    cases how with
    | finish vs => exact Tracks.pure _ rfl
    | invoke g vs =>
      apply Tracks.bindResult (he _ _ _ _)
      · rintro ⟨vals,k⟩
        cases n with
        | zero => exact Tracks.pure _ trivial
        | succ prev => exact ih (min k prev) (by omega) _ (.returned vals)
      · intro z; exact Tracks.pure _ trivial

variable [DecidableEq N] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [den : DialectDenote d (PublicM d E A (TraceState N w))]

structure Recording (resp : Respond d (PublicM d E A (TraceState N w))) : Prop where
  denote : ∀ n o args, isTerminator o = false → callee? o = none →
    Tracks n (fun _ z => z=n) (ExceptT.lift (den.denote o args))
  exit : ∀ n o args, isTerminator o = true → Tracks n (fun _ z => z=n) (ExceptT.lift (den.exit o args))
  pick : ∀ n o good args, callee? o = some .picked → Tracks n (fun _ z => z=n) (ExceptT.lift (den.pick o good args))
  hooks : HooksKeep (E := E) (A := A) (R := CallbackWorld.Request d) (T := CallbackWorld.Returned d)
    (σ := TraceState N w) d
  respond : ∀ n mod g ts rs phase, Tracks (n+phase.depth) (fun how z => z=n+CallbackWorld.transferDepth (.ok how))
    (ExceptT.lift (resp mod g ts rs phase))

theorem tracks_stuck {ε A R T σ V : Type} (n : Nat) (q : V → Nat → Prop) (er : Stuck) :
    Tracks n q (liftExcept (.error er) : RecordedM ε A R T σ V) := by
  intro rev history s e path
  cases (TraceM.run_liftExcept _ _ _).1 path
  exact ⟨n,history,trivial⟩

omit [DialectCall d] in
/-- An interactive call keeps the depth of its record when the world's rule
does, on every arguments and result types: a marked declaration's frame
adds only its hooks, which keep it. -/
theorem Tracks.interactCall
    (hooks : HooksKeep (E := E) (A := A) (R := CallbackWorld.Request d)
      (T := CallbackWorld.Returned d) (σ := TraceState N w) d) {base : Nat}
    {apply : Module d → Name → List d.Ty → List (DVal d) → List d.Ty → (fuel : Nat) →
      ((k : Nat) → k ≤ fuel → Func d → List (DVal d) →
        BodyResult d (PublicM d E A (TraceState N w))) → BodyResult d (PublicM d E A (TraceState N w))}
    {M : Module d} {name : Name} {ts : List d.Ty} {args : List (DVal d)} {rs : List d.Ty}
    {site : List (List Attr)}
    {fuel : Nat} {enter : (k : Nat) → k ≤ fuel → Func d → List (DVal d) →
      BodyResult d (PublicM d E A (TraceState N w))}
    (h : ∀ name args rs, Tracks base (returnedAt base) (apply M name ts args rs fuel enter)) :
    Tracks base (returnedAt base) (CallInteraction.interactCall apply M name ts args rs site fuel enter) := by
  unfold CallInteraction.interactCall
  split
  · next e _ =>
    unfold Func.extCallAwait
    split
    · refine Tracks.bindSame (hooks.resultSlots Keeps.bindRelation _ _ base) fun _ => Tracks.frame ?_
      refine Tracks.bindSame (hooks.enterArgs Keeps.bindRelation _ _ base) fun _ =>
        Tracks.bindResult (h _ _ _) ?_ ?_
      · rintro ⟨vs, k⟩
        dsimp only
        split
        · exact Tracks.bindSame (hooks.leaveResults Keeps.bindRelation _ _ _ base) fun _ => Tracks.pure _ rfl
        · exact tracks_stuck _ _ _
      · exact fun _ => Tracks.pure _ trivial
    · exact h _ _ _
  · exact h _ _ _

theorem runOps_tracks (resp : Respond d (PublicM d E A (TraceState N w))) (rules : Recording resp)
    (mod : Module d) (fuel : Nat) : ∀ base f env os,
    Tracks base (returnedAt base) (Func.runOps (protocol := .ofResponses resp) mod fuel f env os) := by
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro base f env os
    match fuel,os with
    | 0,_ => rw [Func.runOps]; exact Tracks.pure _ trivial
    | _+1,[] => rw [Func.runOps]; exact tracks_stuck _ _ _
    | n+1,o::os =>
      have ext (m : Nat) (hm : m ≤ n) (g : Name) (ts rs : List d.Ty) (phase : CallBoundary d) :
          Tracks (base+phase.depth) (returnedAt base)
            (exchange (resp mod g ts rs) m (fun k _ target vs =>
              Func.callWith (fun g env os => Func.runOps (protocol := .ofResponses resp) mod k g env os)
                target vs) m (Nat.le_refl _) phase) := by
        apply exchange_tracks _ base (rules.respond base mod g ts rs)
        intro k hk g vs
        exact Tracks.callWith rules.hooks fun _ _ _ => ih k (by omega) _ _ _ _
      simp only [Func.runOps, ofResponses]
      all_goals repeat' first
        | apply Tracks.pure; first | rfl | trivial
        | apply tracks_stuck
        | apply Tracks.bindSame (Tracks.liftExcept _); intro _
        | apply Tracks.bindSame (rules.exit _ _ _ (by assumption)); intro _
        | apply Tracks.bindSame (rules.pick _ _ _ _ (by assumption)); intro _
        | apply Tracks.bindSame (rules.denote _ _ _ (by simpa using ‹¬isTerminator o.op = true›) (by assumption)); intro _
        | apply Tracks.bindResult; rotate_left; intro _; rotate_left; intro _; exact Tracks.pure _ trivial; rotate_left
        | (apply Tracks.callWith rules.hooks; intro _ _ _)
        | (apply Tracks.tailBody rules.hooks; intro _ _ _)
        | (apply Tracks.interactCall rules.hooks; intro _ _ _; exact ext _ (by omega) _ _ _ (.invoke _))
        | exact ext _ (by omega) _ _ _ (.invoke _)
        | exact ih _ (by omega) _ _ _ _
        | split

end Koan.CallInteraction
