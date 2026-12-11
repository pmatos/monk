import Koan.Execution.ExternalCallPlaces
import Koan.Execution.CallbackSites

/-!
# Contracts at program and callback entries

The changed body supplies its local behavior. An unchanged body inherits the program guard at its entry. A world request applies the same entry test to the function actually reached, and a suspended declaration selects a compatible callback return before continuing.
-/

namespace Koan.CallInteraction

open Memory

variable {V A N : Type} {w : N → Nat}

abbrev RawRun (A N V : Type) (w : N → Nat) :=
  Nat → Paths (TraceEnd (Step A) (TraceState N w) (Except Stuck (Result (V × Nat))))

/-- Body observations expose a returned state and value but hide residual
fuel. The caller still uses that fuel when it resumes its own frame. -/
def fromBody (raw : RawRun A N V w) (n : Nat) : TRun A (V × TraceState N w)
  | .error (r,u) => raw n (.error (r,u))
  | .ok (.ok (.ret (vs,s)),u) => ∃ k, raw n (.ok (.ok (.ret (vs,k)),u,s))
  | .ok (.ok .fuelExhausted,u) => ∃ s, raw n (.ok (.ok .fuelExhausted,u,s))
  | .ok (.error reason,u) => ∃ s, raw n (.ok (.error reason,u,s))

variable [DecidableEq N] [HRefinement V V] [HRefinement A A]

/-- Observable refinement of a changed function supplies its local contract
at every reached call. Its source may spend a different amount of fuel or
hit UB before the end of the target's observed prefix. -/
theorem fromBody_allowed {src tgt : RawRun A N V w}
    (refines : traceObservable (fromBody src) ⊑ traceObservable (fromBody tgt)) {n out} (path : tgt n out) :
    TAllowed src out := by
  have ub : ∀ {tr : List A} {r : String} {mt : List (Step A)}, traceObservable (fromBody src) (.ub tr r) →
      (∀ (i : Nat) (a : A), tr[i]? = some a → ∃ b, (Step.actsOf mt)[i]? = some b ∧ a ⊑ b) → TSomeUB src mt := by
    rintro tr r mt ⟨N,u,h,rfl⟩ pre
    exact ⟨N,r,u,h,List.isRefinedPrefix_of_getElem? pre⟩
  rcases out with ⟨r,t⟩ | ⟨(_ | (⟨vs,k⟩ | _)),t,s⟩
  · obtain ⟨before,observed,relation⟩ := refines (.ub (Step.actsOf t) r) ⟨n,t,path,rfl⟩
    match before,observed,relation with
    | .ub u q, seen, rel => exact ub seen (fun i a h => rel i a h)
    | .ret _ _,_,rel | .diverge _,_,rel | .reacts _,_,rel => exact (rel : False).elim
  · trivial
  · obtain ⟨before,observed,relation⟩ := refines (.ret (Step.actsOf t) (vs,s)) ⟨n,t,⟨k,path⟩,rfl⟩
    match before,observed,relation with
    | .ub u q, seen, rel => exact .inl (ub seen (fun i a h => rel i a h))
    | .ret u (ys,last), seen,rel =>
      obtain ⟨m,v,⟨i,ret⟩,htrace⟩ := seen
      subst u
      exact .inr ⟨m,ys,i,v,last,ret,rel.2.1,rel.1,rel.2.2⟩
    | .diverge _,_,rel | .reacts _,_,rel => exact (rel : False).elim
  · trivial

end Koan.CallInteraction

namespace Koan.CallbackWorld

open Memory CallInteraction

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d]
  [DialectCall d] [DialectEffects d] [DialectTrace d] [DialectValidation d]
  [TyRefinement d.Ty] [TyPointers d.Ty] {N : Type} [DecidableEq N]
  (lay : N → MemLayout) (names : Nat → N) (ρ : DialectEffects.Mem d → N) (items : RunItems)
  (surface : Surface d (DialectTrace.Event d) (DialectTrace.Answer d)) (access : Permissions d)

abbrev PhasesAt (d : Dialect) [TyDenote d.Ty] (N : Type) (w : N → Nat) :=
  Name → List d.Ty → List d.Ty → Gate d N w

abbrev ReplacedAt (d : Dialect) [TyDenote d.Ty] (N : Type) (w : N → Nat) :=
  Func d → CallInputRel d (TraceState N w)

def EntryFor (G : Guarded d N (unitsOf lay)) (atCall : ReplacedAt d N (unitsOf lay)) (rename : Func d → Func d)
    (f : Func d) (args : List (DVal d)) (s : TraceState N (unitsOf lay)) (args' : List (DVal d)) (t : TraceState N (unitsOf lay)) : Prop :=
  (f = rename f → Entry G f args s args' t) ∧ (f ≠ rename f → atCall f args s args' t)

/-- The caller selects typed inputs to a definition or declaration. The
suspended declaration selects one matching source callback return when
one exists. Callback entry requirements apply only to an actual request
admitted from paired phases at this declaration. -/
structure Conditions (G : Guarded d N (unitsOf lay)) (atCall : ReplacedAt d N (unitsOf lay))
    (gate : PhasesAt d N (unitsOf lay)) (src tgt : Module d) (rename : Func d → Func d) : Prop where
  keeps : letI := markedOps (d := d) lay ρ items
    Keeps (markedResponse (d := d) lay names surface access) src tgt G
  select : letI := markedOps (d := d) lay ρ items
    ∀ {f env env' o os s t args args' n k sym ts} {vs' : HVector toType ts} {u' : List (Step (Acts d))} {before'},
      G ⟨f,env,o::os,s⟩ ⟨f,env',o::os,t⟩ → env.operands (sig o.op) o.operands = .ok args →
      env'.operands (sig o.op) o.operands = .ok args' → o.ownsCoreRegion = false → isTerminator o.op = false →
      Func.TCallsAt tgt o args' t n sym ts vs' k u' before' →
      (∃ vs u before, Selected src args s n k sym vs vs' u u' before before') →
      ∃ vs u before, Selected src args s n k sym vs vs' u u' before before' ∧
        match src.func? sym with
        | some g => EntryFor lay G atCall rename g vs.toDVals before vs'.toDVals before'
        | none => gate sym ts (returnTypes o.op) (.invoke vs.toDVals) before (.invoke vs'.toDVals) before'
  tailSelect : letI := markedOps (d := d) lay ρ items
    ∀ {f env env' o os s t args args' n k sym ts g} {vs' : HVector toType ts} {u' : List (Step (Acts d))} {before'},
      G ⟨f,env,o::os,s⟩ ⟨f,env',o::os,t⟩ → env.operands (sig o.op) o.operands = .ok args →
      env'.operands (sig o.op) o.operands = .ok args' → o.ownsCoreRegion = false → isTerminator o.op = true →
      Func.TTailsAt tgt f o args' t n sym ts vs' k u' before' → src.func? sym = some g →
      (∃ vs u before, TailSelected src f args s n k sym vs vs' u u' before before') →
      ∃ vs u before, TailSelected src f args s n k sym vs vs' u u' before before' ∧
        EntryFor lay G atCall rename g vs.toDVals { before with mem := before.mem.exit }
          vs'.toDVals { before' with mem := before'.mem.exit }
  agrees : ∀ sym ts rs p s q t, gate sym ts rs p s q t → boundaryGuard (d := d) lay names p s q t
  invites : ∀ sym ts rs g vals s t, Invited (gate sym ts rs) surface access names src tgt rename sym ts rs g vals s t →
    EntryFor lay G atCall rename g vals s vals t
  resumes : ∀ sym ts rs, ReturnGuard rename (Invited (gate sym ts rs) surface access names src tgt rename sym ts rs)
    (gate sym ts rs) (enterBody lay names ρ items surface access src) (enterBody lay names ρ items surface access tgt)

end Koan.CallbackWorld

namespace Koan.CallbackWorld

open Memory CallInteraction

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d]
  [DialectCall d] [DialectEffects d] [DialectTrace d] [DialectValidation d]
  [TyRefinement d.Ty] [TyPointers d.Ty] {N : Type} [DecidableEq N]
  (lay : N → MemLayout) (names : Nat → N) (ρ : DialectEffects.Mem d → N) (items : RunItems)
  (surface : Surface d (DialectTrace.Event d) (DialectTrace.Answer d)) (access : Permissions d)
  {G : Guarded d N (unitsOf lay)} {atCall : ReplacedAt d N (unitsOf lay)}
  {gate : PhasesAt d N (unitsOf lay)} {src tgt : Module d} {rename : Func d → Func d}

theorem Conditions.site (guards : Conditions lay names ρ items surface access G atCall gate src tgt rename)
    (tables : Tables access rename src tgt) (decs : ∀ sym ts rs, src.declares sym ts rs = tgt.declares sym ts rs)
    (unmarked : src.Unmarked) (unmarkedTgt : tgt.Unmarked)
    (mono : surface.Monotone) (refl : ∀ vs : List (DVal d), vs ⊑ vs)
    {n f env env' o os s t} (paired : G ⟨f,env,o::os,s⟩ ⟨f,env',o::os,t⟩)
    (bodies : ∀ g args a args' b, (∃ sym, src.func? sym = some g) → args ⊑ args' → a ⊑ b →
      EntryFor lay G atCall rename g args a args' b → ∀ k, k ≤ n → ∀ out,
      (enterBody lay names ρ items surface access tgt k (rename g) args').run b out →
      TAllowed (fun m => (enterBody lay names ρ items surface access src m g args).run a) out) :
    letI := markedOps (d := d) lay ρ items
    Site (markedResponse (d := d) lay names surface access) src tgt n env env' o s t := by
  letI := markedOps (d := d) lay ρ items
  intro args args' operands operands' reg nonterm k sym ts vs' u' before' target candidate
  obtain ⟨vs,u,before,matchAt,accepted⟩ := guards.select paired operands operands' reg nonterm target candidate
  refine ⟨vs,u,before,matchAt,?_⟩
  let rs := returnTypes o.op
  have within := target.le.1
  cases h : src.func? sym with
  | some g =>
    have h' : tgt.func? sym = some (rename g) := by simp [tables.lookup,h]
    simp only [h] at accepted
    simp only [dispatch,h,h']
    exact bodies g _ _ _ _ ⟨sym,h⟩ (HVector.toDVals_isRefinedBy matchAt.2.1) matchAt.2.2.2 accepted k within
  | none =>
    have h' : tgt.func? sym = none := by simp [tables.lookup,h]
    simp only [h] at accepted
    simp only [dispatch,h,h',decs]
    split
    · intro out reached
      rw [CallInteraction.interactCall_unmarked unmarkedTgt] at reached
      simp only [CallInteraction.interactCall_unmarked unmarked]
      apply exchange_allowed rename (Invited (gate sym ts rs) surface access names src tgt rename sym ts rs) (gate sym ts rs) refl
        (enterBody_up lay names ρ items surface access src unmarked) _ k _ (guards.resumes sym ts rs) k (Nat.le_refl _) _ _ _ _ accepted _ reached
      · intro p a q b atPhase
        obtain ⟨related,states,escaped⟩ := guards.agrees sym ts rs p a q b atPhase
        cases related <;> apply matches_invited (gate sym ts rs) _ surface mono access names tables sym ts rs states _ atPhase escaped
        all_goals constructor <;> assumption
      · intro g vals a b invited j younger out run
        exact bodies g vals a vals b invited.named (refl _) (by obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,refined⟩ := invited; exact refined)
          (guards.invites sym ts rs g vals a b invited) j (Nat.le_trans younger within) out run
    · intro out noDecl
      cases noDecl
      trivial

/-- A tail call's guard gives the selected function's entry condition at
the states with the caller's frame left. -/
theorem Conditions.tailSite (guards : Conditions lay names ρ items surface access G atCall gate src tgt rename)
    (tables : Tables access rename src tgt) {n f env env' o os s t} (paired : G ⟨f,env,o::os,s⟩ ⟨f,env',o::os,t⟩)
    (bodies : ∀ g args a args' b, (∃ sym, src.func? sym = some g) → args ⊑ args' → a ⊑ b →
      EntryFor lay G atCall rename g args a args' b → ∀ k, k ≤ n → ∀ out,
      (enterBody lay names ρ items surface access tgt k (rename g) args').run b out →
      TAllowed (fun m => (enterBody lay names ρ items surface access src m g args).run a) out) :
    letI := markedOps (d := d) lay ρ items
    TailSite (markedResponse (d := d) lay names surface access) src tgt n f env env' o s t := by
  letI := markedOps (d := d) lay ρ items
  intro args args' operands operands' reg term k sym ts vs' u' before' target g' found' results' candidate
  cases hg : src.func? sym with
  | none => simp [tables.lookup, hg] at found'
  | some g =>
    have h' : tgt.func? sym = some (rename g) := by simp [tables.lookup, hg]
    rw [found'] at h'
    cases h'
    obtain ⟨vs,u,before,matchAt,accepted⟩ := guards.tailSelect paired operands operands' reg term target hg candidate
    refine ⟨vs,u,before,g,matchAt,rfl,(tables.results g).symm.trans results',?_⟩
    exact bodies g _ _ _ _ ⟨sym,hg⟩ (HVector.toDVals_isRefinedBy matchAt.2.1)
      (TraceState.IsRefinedBy.exit matchAt.2.2.2) accepted k target.le.1

omit [TyDenote d.Ty] [DialectSignature d] [DialectEffects d] [DialectTrace d]
  [TyRefinement d.Ty] [TyPointers d.Ty] in
/-- The target can tail-call each symbol that the source can. -/
theorem Tables.tailCallable (tables : Tables access rename src tgt) (ts rs : List d.Ty)
    (as : List (List Attr)) (x : Name)
    (h : src.tailCallable ts rs as x = true) : tgt.tailCallable ts rs as x = true := by
  simp only [Module.tailCallable, tables.lookup] at h ⊢
  cases hx : src.func? x with
  | none => simp [hx] at h
  | some g =>
    simpa [hx, tables.params, tables.results, Func.resultAttrsAll, tables.resultAttrs] using h

end Koan.CallbackWorld
