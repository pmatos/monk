import Koan.Execution.CallbackCompleted
import Koan.Execution.TraceLift

/-!
# Observing completed callback runs

A public entry runs the same framed body as a callback entry. When it returns, its values and reachable memory form the observed end. A fault exposes its ordered prefix, including requests and completed nested events in an interrupted declaration.
-/

namespace Koan.CallbackWorld

variable {d : Dialect} [DecidableEq d.Ty] [DialectValidation d]

omit [DecidableEq d.Ty] [DialectValidation d] in
/-- Replacing a body preserves its module's initial global allocations. -/
theorem globals_replaceBody (M : Module d) (name : Name) (body : Region d) :
    (M.replaceBody name body).table.globals = M.table.globals := by
  simp only [SymbolTable.globals, Module.table, Module.replaceBody, List.filterMap_map]
  congr 1
  funext item
  cases item <;> rfl

omit [DecidableEq d.Ty] [DialectValidation d] in
/-- Replacing a body keeps the module's definitions and external declarations,
in order, so it keeps the order of their allocations. -/
theorem callableNames_replaceBody (M : Module d) (name : Name) (body : Region d) :
    (M.replaceBody name body).table.callableNames = M.table.callableNames := by
  change (M.replaceBody name body).funcs.map (·.name) ++ _ = M.funcs.map (·.name) ++ _
  rw [Module.funcs_replaceBody, Module.externs_replaceBody, List.map_map]
  congr 1

omit [DecidableEq d.Ty] in
/-- Replacing a body gives the same run items: `RunItems.ofTable` reads the
layouts, globals and callable symbols of the table, never a function's body.
So one `items` serves a module and its replacement. -/
theorem runItems_replaceBody (M : Module d) (name : Name) (body : Region d) :
    (M.replaceBody name body).runItems = M.runItems := by
  have aggregates : (M.replaceBody name body).table.aggregates = M.table.aggregates := by
    simp only [SymbolTable.aggregates, Module.table, Module.replaceBody, List.filterMap_map]
    congr 1
    funext item
    cases item <;> rfl
  unfold Module.runItems RunItems.ofTable
  rw [globals_replaceBody, aggregates, callableNames_replaceBody]
  rfl

omit [DecidableEq d.Ty] in
/-- An escaped function handle continues to designate the corresponding
function when a body changes, regardless of preceding globals, functions or
external declarations. -/
theorem funcId_replaceBody (M : Module d) (name : Name) (body : Region d) (target : Name) :
    (M.replaceBody name body).runItems.func? target = M.runItems.func? target := by
  rw [runItems_replaceBody]

/-- Replacing one function's body preserves external declarations,
callback signatures and escaped function handles. `Permissions.exported`
sees the whole function, so its export is kept only by the hypothesis
`link`: the permissions must not read the replaced body. -/
theorem Tables.replaceBody (access : Permissions d) (M : Module d) (name : Name) (body : Region d)
    (link : ∀ f, access.exported (f.replaceBody name body) = access.exported f) :
    Tables access (Func.replaceBody name body) M (M.replaceBody name body) where
  lookup := Module.func?_replaceBody M name body
  params _ := rfl
  results _ := rfl
  resultAttrs _ := rfl
  exported := link
  allocations := funcId_replaceBody M name body
  promises _ _ _ := by simp [noCallback, Module.externs_replaceBody]

end Koan.CallbackWorld

namespace Koan.CallInteraction

open Memory

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  {m : Type → Type} [Monad m] [LawfulMonad m] [MonadFrame m] [DialectDenote d m]

omit [LawfulMonad m] in
/-- At top level the interpreter enters the same body as a callback.
Only the residual budget is discarded on its return. -/
theorem run_enter (respond : Respond d m) (M : Module d) (f : Func d) (args : HVector toType (f.params.map (·.2))) (fuel : Nat) :
    f.run (interaction := .ofResponses respond) M args fuel =
      (enter respond M fuel f args.toDVals >>= fun | .ret (vs,_) => pure (.ret vs) | .fuelExhausted => pure .fuelExhausted) := by
  simp only [Func.run,enter]
  congr 1

end Koan.CallInteraction

namespace Koan.CallbackWorld

open Memory CallInteraction

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d]
  [DialectCall d] [DialectEffects d] [DialectTrace d] [DialectValidation d]
  [TyRefinement d.Ty] [TyPointers d.Ty] {N : Type} [DecidableEq N]
  (lay : N → MemLayout) (names : Nat → N) (ρ : DialectEffects.Mem d → N) (items : RunItems)
  (surface : Surface d (DialectTrace.Event d) (DialectTrace.Answer d)) (access : Permissions d)
  (M : Module d) (f : Func d) (args : HVector toType (f.params.map (·.2))) (initial : TraceState N (unitsOf lay))

/-- The stateful start used by the executable interpreter and the callee
contract have exactly the same observations at each budget. -/
theorem fromEntry_iff (fuel : Nat) (obs : Except (String × List (Step (Acts d)))
    (Except Stuck (Result (List (DVal d) × TraceState N (unitsOf lay))) × List (Step (Acts d)))) :
    fromEntry lay names ρ items surface access M f args.toDVals initial fuel obs ↔ ∃ e,
      runsFrom lay names ρ items surface access M f args initial fuel e ∧ obs = e.withState := by
  letI := markedOps (d := d) lay ρ items
  let response := markedResponse (d := d) lay names surface access
  have equation := run_enter response M f args fuel
  change _ ↔ ∃ e, (f.run (interaction := .ofResponses response) M args fuel).run initial e ∧ obs = e.withState
  rw [equation]
  constructor
  · intro h
    rcases obs with ⟨r,u⟩ | ⟨(_ | (⟨vs,s⟩ | _)),u⟩
    · exact ⟨.error (r,u),(TraceM.run_except_bind _ _ _ _).2 (.inr (.inr ⟨r,u,h,rfl⟩)),rfl⟩
    · obtain ⟨s,hs⟩ := h
      exact ⟨_,(TraceM.run_except_bind _ _ _ _).2 (.inr (.inl ⟨_,u,s,hs,rfl⟩)),rfl⟩
    · obtain ⟨k,ret⟩ := h
      exact ⟨.ok (.ok (.ret vs),u,s),(TraceM.run_except_bind _ _ _ _).2 (.inl ⟨.ret (vs,k),u,s,_,ret,rfl,by simp [TraceEnd.after]⟩),rfl⟩
    · obtain ⟨s,hs⟩ := h
      exact ⟨.ok (.ok .fuelExhausted,u,s),(TraceM.run_except_bind _ _ _ _).2 (.inl ⟨.fuelExhausted,u,s,_,hs,rfl,by simp [TraceEnd.after]⟩),rfl⟩
  · rintro ⟨e,he,rfl⟩
    rcases (TraceM.run_except_bind _ _ _ _).1 he with ⟨how,u,s,fin,entered,back,rfl⟩ | ⟨_,u,s,hs,rfl⟩ | ⟨r,u,h,rfl⟩
    · rcases how with ⟨vs,k⟩ | _
      · cases (TraceM.run_except_pure _ _ _).1 back
        simp only [TraceEnd.after,List.append_nil,TraceEnd.withState,fromEntry,fromBody]
        exact ⟨k,entered⟩
      · cases (TraceM.run_except_pure _ _ _).1 back
        simp only [TraceEnd.after,List.append_nil,TraceEnd.withState,fromEntry,fromBody]
        exact ⟨s,entered⟩
    · exact ⟨s,hs⟩
    · exact h

end Koan.CallbackWorld

namespace Koan.CallInteraction

variable {A V U : Type}

/-- Observe a returned value through its caller's result interface.
All other path endings retain their original trace and reason. -/
def view (f : V → U) (run : TRun A V) : TRun A U
  | .error (r,u) => run (.error (r,u))
  | .ok (.ok (.ret y),u) => ∃ v, run (.ok (.ok (.ret v),u)) ∧ y = f v
  | .ok (.ok .fuelExhausted,u) => run (.ok (.ok .fuelExhausted,u))
  | .ok (.error reason,u) => run (.ok (.error reason,u))

def outcomeView (f : V → U) : TOutcome A V → TOutcome A U
  | .ret t v => .ret t (f v)
  | .ub t why => .ub t why
  | .diverge t => .diverge t
  | .reacts T => .reacts T

theorem observable_view (f : V → U) (r : Nat → TRun A V) (out : TOutcome A U) :
    traceObservable (fun n => view f (r n)) out ↔ ∃ e, traceObservable r e ∧ outcomeView f e = out := by
  constructor
  · intro h
    cases out with
    | ret tr y =>
      obtain ⟨n,t,⟨v,p,rfl⟩,rfl⟩ := h
      exact ⟨.ret (Step.actsOf t) v,⟨n,t,p,rfl⟩,rfl⟩
    | ub t r => exact ⟨.ub t r,h,rfl⟩
    | diverge t => exact ⟨.diverge t,h,rfl⟩
    | reacts T => exact ⟨.reacts T,h,rfl⟩
  · rintro ⟨e,h,rfl⟩
    cases e with
    | ret t v =>
      obtain ⟨n,u,p,rfl⟩ := h
      exact ⟨n,u,⟨v,p,rfl⟩,rfl⟩
    | ub _ _ | diverge _ | reacts _ => exact h

end Koan.CallInteraction

namespace Koan.CallbackWorld

open Memory CallInteraction

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d]
  [DialectCall d] [DialectEffects d] [DialectTrace d] [DialectValidation d]
  [TyRefinement d.Ty] [TyPointers d.Ty] {N : Type} [DecidableEq N]
  (lay : N → MemLayout) (names : Nat → N) (ρ : DialectEffects.Mem d → N) (items : RunItems)
  (surface : Surface d (DialectTrace.Event d) (DialectTrace.Answer d)) (access : Permissions d)
  (μ : Nat → N) (M : Module d) (f : Func d) (args : HVector toType (f.params.map (·.2)))

def snapshot (p : List (DVal d) × TraceState N (unitsOf lay)) : ObservedEnd (unitsOf lay) μ (List (DVal d)) :=
  ⟨p.1,p.2.mem,p.2.escaped,items.globalRoots d ρ⟩

/-- The actual public runs are the stateful guarded caller runs observed
through the module's value, escaped allocations and allocation contents. -/
theorem observed_eq_view (fuel : Nat) :
    observedRuns lay names ρ items surface access μ M f args fuel =
      view (snapshot (d := d) lay ρ items μ) (fromEntry lay names ρ items surface access M f args.toDVals
        (TraceState.init (RunItems.start d lay ρ items)) fuel) := by
  let s := TraceState.init (RunItems.start d lay ρ items)
  funext obs
  apply propext
  constructor
  · rintro ⟨e,h,rfl⟩
    have raw := (fromEntry_iff lay names ρ items surface access M f args s fuel e.withState).2 ⟨e,h,rfl⟩
    rcases e with ⟨why,t⟩ | ⟨(_ | (vs | _)),t,last⟩
    · exact raw
    · exact raw
    · exact ⟨(vs,last),raw,rfl⟩
    · exact raw
  · intro h
    rcases obs with ⟨why,t⟩ | ⟨(_ | (v | _)),t⟩
    · obtain ⟨e,he,eq⟩ := (fromEntry_iff lay names ρ items surface access M f args s fuel _).1 h
      rcases e with ⟨_,_⟩ | ⟨(_ | (_ | _)),_,_⟩ <;> cases eq <;> exact ⟨_,he,rfl⟩
    · obtain ⟨e,he,eq⟩ := (fromEntry_iff lay names ρ items surface access M f args s fuel _).1 h
      rcases e with ⟨_,_⟩ | ⟨(_ | (_ | _)),_,_⟩ <;> cases eq <;> exact ⟨_,he,rfl⟩
    · obtain ⟨⟨vs,last⟩,h,rfl⟩ := h
      obtain ⟨e,he,eq⟩ := (fromEntry_iff lay names ρ items surface access M f args s fuel _).1 h
      rcases e with ⟨_,_⟩ | ⟨(_ | (_ | _)),_,_⟩ <;> cases eq <;> exact ⟨_,he,rfl⟩
    · obtain ⟨e,he,eq⟩ := (fromEntry_iff lay names ρ items surface access M f args s fuel _).1 h
      rcases e with ⟨_,_⟩ | ⟨(_ | (_ | _)),_,_⟩ <;> cases eq <;> exact ⟨_,he,rfl⟩

end Koan.CallbackWorld

namespace Koan.CallInteraction

variable {A U V : Type} [HRefinement A A] [HRefinement U U] [HRefinement V V]

theorem outcomeView_refines (f : U → V) (map : ∀ a b, a ⊑ b → f a ⊑ f b)
    {s t : TOutcome A U} (h : s ⊑ t) : outcomeView f s ⊑ outcomeView f t := by
  cases s <;> cases t <;> first | exact h | exact h.elim | exact ⟨h.1,map _ _ h.2⟩

end Koan.CallInteraction

namespace Koan.CallbackWorld

open Memory CallInteraction

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d]
  [DialectCall d] [DialectEffects d] [DialectTrace d] [DialectValidation d]
  [TyRefinement d.Ty] [TyPointers d.Ty] {N : Type} [DecidableEq N]
  (lay : N → MemLayout) (names : Nat → N) (ρ : DialectEffects.Mem d → N) (items : RunItems)
  (surface : Surface d (DialectTrace.Event d) (DialectTrace.Answer d)) (access : Permissions d)
  {G : Guarded d N (unitsOf lay)} {atCall : ReplacedAt d N (unitsOf lay)}
  {gate : PhasesAt d N (unitsOf lay)}

omit [DecidableEq d.Ty] [DialectSignature d] [DialectCall d] [DialectTrace d] [DialectValidation d] in
theorem snapshot_refines (μ : Nat → N) (trans : ∀ {ty : d.Ty} {a b c : ⟦ty⟧},
    TyRefinement.IsRefinedBy a b → TyRefinement.IsRefinedBy b c → TyRefinement.IsRefinedBy a c)
    (a b : List (DVal d) × TraceState N (unitsOf lay)) (h : a ⊑ b) : snapshot lay ρ items μ a ⊑ snapshot lay ρ items μ b := by
  obtain ⟨vals,st⟩ := a
  obtain ⟨vals',st'⟩ := b
  obtain ⟨values,mem,escaped⟩ := h
  change End.mk vals st.mem st.escaped (items.globalRoots d ρ) ⊑ End.mk vals' st'.mem st'.escaped (items.globalRoots d ρ)
  rw [escaped]
  exact End.isRefinedBy_of_mem (List.isRefinedBy_trans (DVal.isRefinedBy_trans trans)) _ values mem

/-- At the public module entry, replacing a body also refines all completed
outcomes of its callers when the world can reach the changed function
through a callback. Earlier UB preserves its observed prefix. -/
theorem replaceBody_completed (hooks : CallbackHooksLaws lay ρ items)
    (M : Module d) (symbol : Name) (body : Region d) (μ : Nat → N)
    {f : Func d} (h293 : TraceHooksDefaultOn (f :: M.funcs) ∨
      ∀ g, (∃ sym, M.func? sym = some g) → g = g.replaceBody symbol body)
    (hU : M.Unmarked) (hU' : (M.replaceBody symbol body).Unmarked)
    (guards : Conditions lay names ρ items surface access G atCall gate M (M.replaceBody symbol body) (Func.replaceBody symbol body))
    (link : ∀ g, access.exported (g.replaceBody symbol body) = access.exported g)
    (mono : surface.Monotone) (refl : ∀ vs : List (DVal d), vs ⊑ vs)
    (trans : ∀ {ty : d.Ty} {a b c : ⟦ty⟧}, TyRefinement.IsRefinedBy a b → TyRefinement.IsRefinedBy b c → TyRefinement.IsRefinedBy a c)
    (boxes : BlackBoxes lay names ρ items surface access M (M.replaceBody symbol body) (Func.replaceBody symbol body) atCall)
    (ordinary : ∀ g, g = f ∨ (∃ sym, M.func? sym = some g) → ∀ block ∈ g.blocks, Ordinary lay ρ items block.body)
    (args : HVector toType (f.params.map (·.2)))
    (entry : letI := markedOps (d := d) lay ρ items; let s := TraceState.init (RunItems.start d lay ρ items)
      Entry (Acts d) G f args.toDVals s args.toDVals s)
    {out} (complete : ¬out.Diverges)
    (path : traceObservable (observedRuns lay names ρ items surface access μ (M.replaceBody symbol body) f args) out) :
    ∃ before, traceObservable (observedRuns lay names ρ items surface access μ M f args) before ∧ before ⊑ out := by
  let s := TraceState.init (RunItems.start d lay ρ items)
  have project (m : Module d) : observedRuns lay names ρ items surface access μ m f args =
      fun n => view (snapshot (d := d) lay ρ items μ) (fromEntry lay names ρ items surface access m f args.toDVals s n) :=
    funext (observed_eq_view lay names ρ items surface access μ m f args)
  rw [project] at path ⊢
  obtain ⟨target,reached,rfl⟩ := (observable_view _ _ _).1 path
  have done : ¬target.Diverges := by cases target <;> exact complete
  obtain ⟨before,source,refines⟩ := completed_refines lay names ρ items surface access hooks (h293.imp_left (·.replaceBody symbol body)) guards
    (Tables.replaceBody access M symbol body link) (fun x ts rs => (Module.declares_replaceBody M symbol body x ts rs).symm)
    (fun ts rs x => by rw [Module.callable_replaceBody]; exact id) hU hU' mono refl boxes ordinary
    (refl _) (TraceState.isRefinedBy_refl _) entry done reached
  exact ⟨outcomeView _ before,(observable_view _ _ _).2 ⟨before,source,rfl⟩,
    outcomeView_refines _ (snapshot_refines lay ρ items μ trans) refines⟩

end Koan.CallbackWorld
