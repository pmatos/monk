import Koan.Execution.CallbackCompleted

/-!
# A module compared with itself across callbacks

The hypotheses of `CallbackWorld.completed_refines` can hold together. With
the same module on both sides and no function renamed, equality guards
every configuration, every entry and every phase at a declaration, when a
call enters its callee in one way (`EntersOnce`), as with the default hooks.
A marked call enters its frame in the source with the target's own slots
and arguments. Each condition then follows from determinism of entry and of the world's
step on equal inputs, and from reflexive refinement of values, acts and
states.
No function changes, so no black box is needed.
-/

namespace Koan.CallbackWorld

open Memory CallInteraction

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d]
  [DialectCall d] [DialectEffects d] [DialectTrace d] [DialectValidation d]
  [TyRefinement d.Ty] [TyPointers d.Ty] {N : Type} [DecidableEq N]
  (lay : N → MemLayout) (names : Nat → N) (ρ : DialectEffects.Mem d → N) (items : RunItems)
  (surface : Surface d (DialectTrace.Event d) (DialectTrace.Answer d)) (access : Permissions d)

/-- Equal phases in equal states at every declaration. -/
def sameGate : PhasesAt d N (unitsOf lay) := fun _ _ _ p s q t => p = q ∧ s = t

omit [DialectCall d] [DialectEffects d] [DialectTrace d] [DialectValidation d]
  [TyPointers d.Ty] in
/-- Entering a function twice on the same values gives the same frame, when
a call enters its callee in one way. -/
theorem entry_self {M : Type} [DecidableEq M] {w : M → Nat} {A : Type}
    [DialectDenote d (TraceM (Step A) (TraceState M w))] (once : EntersOnce (Step A) M w d)
    {g : Func d} {vs : List (DVal d)} {s : TraceState M w} :
    Entry A (fun c c' => c = c') g vs s vs s := by
  intro ops genv' t₁ s₁ env₁ t₁' s₁' env₁' _ hE hE' _ _
  obtain ⟨rfl, rfl⟩ := once.1 hE hE'
  rfl

omit [DialectCall d] [DialectEffects d] [DialectTrace d] [DialectValidation d]
  [TyPointers d.Ty] in
/-- And so does entering it twice in its caller's place. -/
theorem tailEntry_self {M : Type} [DecidableEq M] {w : M → Nat} {A : Type}
    [DialectDenote d (TraceM (Step A) (TraceState M w))] (once : EntersOnce (Step A) M w d)
    {g : Func d} {vs : List (DVal d)} {s : TraceState M w} :
    TailEntry A (fun c c' => c = c') g vs s vs s := by
  intro ops genv' t₁ s₁ env₁ t₁' s₁' env₁' _ hE hE' _ _
  obtain ⟨rfl, rfl⟩ := once.2 hE hE'
  rfl

omit [TyDenote d.Ty] [DialectSignature d] [DialectCall d] [DialectEffects d] [DialectTrace d]
  [TyRefinement d.Ty] [TyPointers d.Ty] in
/-- A module and itself have the same tables. -/
theorem Tables.self (M : Module d) : Tables access id M M where
  lookup _ := by simp
  params _ := rfl
  results _ := rfl
  resultAttrs _ := rfl
  exported _ := rfl
  allocations _ := rfl
  promises _ _ := rfl

/-- No function of a module compared with itself changes. -/
theorem BlackBoxes.self (M : Module d) (atCall : ReplacedAt d N (unitsOf lay)) :
    BlackBoxes lay names ρ items surface access M M id atCall :=
  fun _ _ changed => (changed rfl).elim

omit [DecidableEq d.Ty] [DialectSignature d] [DialectCall d] [DialectEffects d] [DialectTrace d]
  [DialectValidation d] [TyPointers d.Ty] in
/-- Lists of typed values refine themselves when values do. -/
theorem dvals_refl (values : ∀ {ty : d.Ty} (v : ⟦ty⟧), TyRefinement.IsRefinedBy v v) :
    ∀ vs : List (DVal d), vs ⊑ vs :=
  List.isRefinedBy_refl (fun ⟨_, v⟩ => ⟨rfl, values v⟩)

/-- Equality of configurations, entries and phases satisfies every
condition of a comparison of a module with itself, given reflexive
refinement of values and acts, when a call enters its callee in one way. -/
theorem Conditions.self (M : Module d) (atCall : ReplacedAt d N (unitsOf lay))
    (values : ∀ {ty : d.Ty} (v : ⟦ty⟧), TyRefinement.IsRefinedBy v v) (acts : ∀ a : Acts d, a ⊑ a)
    (once : letI := markedOps (d := d) lay ρ items; EntersOnce (Step (Acts d)) N (unitsOf lay) d) :
    Conditions lay names ρ items surface access (fun c c' => c = c') atCall (sameGate lay) M M id where
  keeps := @Keeps.eq d _ _ _ _ (Acts d) N _ (unitsOf lay) _ _ (markedOps (d := d) lay ρ items)
    (markedResponse (d := d) lay names surface access) M (fun v => values v) acts
  select := by
    letI := markedOps (d := d) lay ρ items
    intro f env env' o os s t args args' n k sym ts vs' u' before' paired ha ha' _ _ calls _
    cases paired
    rw [ha] at ha'
    cases ha'
    refine ⟨vs',u',before',⟨calls,HVector.forall₂_refl (fun v => values v) vs',
      Step.list_isRefinedBy_refl acts u',TraceState.isRefinedBy_refl _⟩,?_⟩
    split
    · exact ⟨fun _ => entry_self once,fun changed => (changed rfl).elim⟩
    · exact ⟨rfl,rfl⟩
  tailSelect := by
    letI := markedOps (d := d) lay ρ items
    intro f env env' o os s t args args' n k sym ts g vs' u' before' paired ha ha' _ _ target _ _
    cases paired
    rw [ha] at ha'
    cases ha'
    exact ⟨vs',u',before',⟨target,HVector.forall₂_refl (fun v => values v) vs',
      Step.list_isRefinedBy_refl acts u',TraceState.isRefinedBy_refl _⟩,
      fun _ => tailEntry_self once,fun changed => (changed rfl).elim⟩
  frames := by
    rintro _ _ _ _ _ _ _ _ _ _ t₁' s₁' a' t₂' s₂' _ _ ⟨same, rfl⟩ slots args
    cases same
    exact ⟨t₁', s₁', a', t₂', s₂', slots, args, Step.list_isRefinedBy_refl acts _,
      Step.list_isRefinedBy_refl acts _, rfl, rfl⟩
  agrees := by
    rintro _ _ _ p s _ _ ⟨rfl,rfl⟩
    refine ⟨?_,TraceState.isRefinedBy_refl _,rfl⟩
    cases p with
    | invoke xs => exact .invoke (dvals_refl values xs)
    | returned xs => exact .returned (dvals_refl values xs)
  invites := by
    letI := markedOps (d := d) lay ρ items
    intro _ _ _ g vals s t invited
    cases Invited.equal invited
    exact ⟨fun _ => entry_self once,fun changed => (changed rfl).elim⟩
  resumes := by
    intro _ _ _ g args s t invited n vs' k' u' t' path _
    cases Invited.equal invited
    exact ⟨n,vs',k',u',t',path,dvals_refl values vs',List.isRefinedBy_refl acts _,TraceState.isRefinedBy_refl _,rfl,rfl⟩

/-- `completed_refines` applies to a module compared with itself: every
completed observation of an entry is refined by one of the same entry.
Besides reflexive refinement of values and acts and a monotone surface, it
needs every block of the entry and of the module's functions to be
`Ordinary`, as `completed_refines` does. No function changes, so the
contract at a replaced call is never consulted. It takes the laws of what a
call does at the places of a signature, and calls that enter their callees
in one way, as with the default hooks. -/
theorem completed_refines_self (hooks : CallbackHooksLaws lay ρ items)
    (once : letI := markedOps (d := d) lay ρ items; EntersOnce (Step (Acts d)) N (unitsOf lay) d)
    (M : Module d)
    (values : ∀ {ty : d.Ty} (v : ⟦ty⟧), TyRefinement.IsRefinedBy v v)
    (acts : ∀ a : Acts d, a ⊑ a) (mono : surface.Monotone)
    {f : Func d} (ordinary : ∀ g, g = f ∨ (∃ sym, M.func? sym = some g) →
      ∀ block ∈ g.blocks, Ordinary lay ρ items block.body)
    {vals : List (DVal d)} {s : TraceState N (unitsOf lay)} {out} (complete : ¬out.Diverges)
    (path : traceObservable (fromEntry lay names ρ items surface access M f vals s) out) :
    ∃ before, traceObservable (fromEntry lay names ρ items surface access M f vals s) before ∧ before ⊑ out :=
  letI := markedOps (d := d) lay ρ items
  completed_refines lay names ρ items surface access hooks (.inr fun _ _ => rfl)
    (Conditions.self lay names ρ items surface access M (fun _ => ExtAgree.always) values acts
      once)
    (Tables.self access M) (fun _ _ _ => rfl) (fun _ _ _ h => h) (fun _ _ _ => rfl) mono (dvals_refl values)
    (BlackBoxes.self lay names ρ items surface access M (fun _ => ExtAgree.always)) ordinary
    (dvals_refl values vals) (TraceState.isRefinedBy_refl s)
    (entry_self once) complete path

end Koan.CallbackWorld
