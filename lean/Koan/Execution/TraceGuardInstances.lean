import Koan.Execution.TraceGuard

/-!
# Guards that hold of every run

Where two external calls always agree, as in a dialect whose external calls
show no event, the set of all pairs of configurations is a guard
(`TCfg.Guard.always`). In one module whose calls enter their callees in one
way (`EntersOnce`), as with the default hooks, so are the pairs of equal
configurations (`TCfg.Guard.eq`). A guard that holds from a function's
entry (`Func.GuardedEntry`) is where a proof of refinement of the
function's runs starts.
-/

namespace Koan

open Memory

variable {A : Type} {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem]
  {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d (TraceM (Step A) (TraceState Mem unit))]
  [DialectExtCall d (TraceM (Step A) (TraceState Mem unit))]
  [HRefinement A A] [TyRefinement d.Ty]

/-- Where two external calls always agree, the set of all pairs of
configurations is a guard: each clause gives back the source's step that
it is handed. -/
theorem TCfg.Guard.of_always {M M' : Module d}
    {atCall : Func d → CallInputRel d (TraceState Mem unit)}
    (all : ∀ g a s a' s', atCall g a s a' s') :
    TCfg.Guard A {} M M' (fun (_ _ : TCfg d Mem unit) => True) atCall where
  operation := fun _ _ _ _ _ _ _ _ => trivial
  next := fun _ _ ⟨c₁, t, F, hn, hm, ht⟩ => ⟨c₁, t, F, hn, hm, ht, trivial⟩
  enter := fun _ _ _ _ _ _ _ _ _ _ _ ⟨cargs, t₀, s₁, hc, hr, ht, hs⟩ =>
    ⟨cargs, t₀, s₁, hc, hr, ht, hs, fun _ _ _ _ _ _ _ _ _ _ _ => trivial, fun _ => all _ _ _ _ _⟩
  tail := fun _ _ _ _ _ _ _ _ _ _ _ ⟨cargs, t₀, s₁, hc, hr, ht, hs⟩ =>
    ⟨cargs, t₀, s₁, hc, hr, ht, hs, fun _ _ _ _ _ _ _ _ _ _ _ => trivial, fun _ => all _ _ _ _ _⟩
  ext := fun _ _ _ _ _ _ _ _ _ _ ⟨cargs, t₀, s₁, hc, hr, ht, hs⟩ =>
    ⟨cargs, t₀, s₁, hc, hr, ht, hs, trivial⟩

/-- The universal relation guards runs when external calls always agree and
black boxes accept every entry. -/
theorem TCfg.Guard.always {M M' : Module d} :
    TCfg.Guard A {} M M' fun (_ _ : TCfg d Mem unit) => True :=
  TCfg.Guard.of_always fun _ _ _ _ _ => trivial

/-- In one module whose calls enter their callees in one way, the pairs of
equal configurations form a guard, under an agreement that every call has
with itself, when the refinement of values and of acts is reflexive: the
source takes the target's own step. -/
theorem TCfg.Guard.eq (once : EntersOnce (Step A) Mem unit d)
    {agree : TraceAgree d (TraceState Mem unit)}
    (hag : ∀ vs s, agree.external vs s vs s)
    (hrefl : ∀ {t : d.Ty} (v : ⟦t⟧), TyRefinement.IsRefinedBy v v) (hA : ∀ a : A, a ⊑ a)
    (hop : ∀ o vs s, agree.operation o vs s vs s) :
    TCfg.Guard A agree M M fun c c' => c = c' where
  operation := fun {c c' o os args args'} hG _ _ hargs hargs' _ _ _ => by
    subst hG
    rw [hargs] at hargs'
    cases hargs'
    exact hop _ _ _
  next := fun {c c' c₁' t' F'} hG hn _ => by
    subst hG
    exact ⟨c₁', t', F', hn, ⟨rfl, rfl, Env.isRefinedBy_refl hrefl _, TraceState.isRefinedBy_refl _⟩,
      List.isRefinedBy_refl hA _, rfl⟩
  enter := fun {c c' o os args args' n n' sym ts cargs' t₀' s₁' g g' body genv'} hG _ _ hargs hargs' _ _
      hc _ _ _ _ => by
    subst hG
    rw [hargs] at hargs'
    cases hargs'
    refine ⟨cargs', t₀', s₁', hc, HVector.forall₂_refl (fun v => hrefl v) _,
      Step.list_isRefinedBy_refl hA _, TraceState.isRefinedBy_refl _, ?_, fun _ => trivial⟩
    intro _ _ _ _ _ _ _ hE hE' _ _
    obtain ⟨rfl, rfl⟩ := once.1 hE hE'
    rfl
  tail := fun {c c' o os args args' n n' sym ts cargs' t₀' s₁' g g' body genv'} hG _ _ hargs hargs' _ _
      hc _ _ _ _ => by
    subst hG
    rw [hargs] at hargs'
    cases hargs'
    refine ⟨cargs', t₀', s₁', hc, HVector.forall₂_refl (fun v => hrefl v) _,
      Step.list_isRefinedBy_refl hA _, TraceState.isRefinedBy_refl _, ?_, fun _ => trivial⟩
    intro _ _ _ _ _ _ _ hE hE' _ _
    obtain ⟨rfl, rfl⟩ := once.2 hE hE'
    rfl
  ext := fun {c c' o os args args' n n' sym ts cargs' t₀' s₁'} hG _ _ hargs hargs' _ _ hc _ _ _ => by
    subst hG
    rw [hargs] at hargs'
    cases hargs'
    exact ⟨cargs', t₀', s₁', hc, HVector.forall₂_refl (fun v => hrefl v) _,
      Step.list_isRefinedBy_refl hA _, TraceState.isRefinedBy_refl _, hag _ _⟩

variable (A) in
/-- A guard holds from the entry of a function on these arguments and traced
states: each of the source's entries into the function, after what the call
does at the places of its signature (#53), is paired in it with each of the
target's that it refines. If entry fails there is no run from it to match. -/
def Func.GuardedEntry
    (agree : TraceAgree d (TraceState Mem unit))
    (M M' : Module d) (f : Func d) (vs : List (DVal d)) (s : TraceState Mem unit)
    (vs' : List (DVal d)) (s' : TraceState Mem unit)
    (atCall : Func d → CallInputRel d (TraceState Mem unit) :=
      fun _ => ExtAgree.always) : Prop :=
  ∃ G, TCfg.Guard A agree M M' G atCall ∧ ∀ body env₀ t s₁ env t' s₁' env',
    f.enter vs' = .ok (body, env₀) → Func.TEnters (Step A) f vs s t s₁ env →
    Func.TEnters (Step A) f vs' s' t' s₁' env' → env.IsRefinedBy env' → s₁ ⊑ s₁' →
    G ⟨f, env, body, s₁⟩ ⟨f, env', body, s₁'⟩

/-- An unconditional external-call rule admits the universal entry guard. -/
theorem Func.GuardedEntry.always {M M' : Module d} {f : Func d} {vs vs' : List (DVal d)}
    {s s' : TraceState Mem unit} : f.GuardedEntry A {} M M' vs s vs' s' :=
  ⟨_, TCfg.Guard.always, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩

/-- When external calls always agree, both the caller and each replaced
callee have the universal guard in their entries. -/
theorem Func.GuardedEntry.replacementAlways {M M' : Module d} {f : Func d} {vs : List (DVal d)}
    {s : TraceState Mem unit} : f.GuardedEntry A {} M M' vs s vs s
      (fun g a t a' t' => g.GuardedEntry A {} M M a t a' t') :=
  ⟨_, TCfg.Guard.of_always (fun _ _ _ _ _ => Func.GuardedEntry.always), fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩

end Koan
