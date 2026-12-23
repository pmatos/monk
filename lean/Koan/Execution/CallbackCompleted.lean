import Koan.Execution.CallbackHooks
import Koan.Execution.CallbackContracts
import Koan.Execution.TraceArgs
import Koan.Execution.TraceShowsObs

/-!
# Completed paths across replacement

Induction over the target budget follows ordinary operations, direct and indirect dispatch, tail calls, arbitrary reentry, and the rest of the caller. A matching source return may need another budget, and source undefined behavior may account for an earlier refined prefix. A program's completed paths are compared once the innermost frame is left; a whole call leaves it.
-/

namespace Koan.CallbackWorld

open Memory CallInteraction

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d]
  [DialectCall d] [DialectEffects d] [DialectTrace d] [DialectValidation d]
  [TyRefinement d.Ty] [TyPointers d.Ty] {N : Type} [DecidableEq N]
  (lay : N → MemLayout) (names : Nat → N) (ρ : DialectEffects.Mem d → N) (items : RunItems)
  (surface : Surface d (DialectTrace.Event d) (DialectTrace.Answer d)) (access : Permissions d)
  {G : Guarded d N (unitsOf lay)} {atCall : ReplacedAt d N (unitsOf lay)}
  {gate : PhasesAt d N (unitsOf lay)} {src tgt : Module d} {rename : Func d → Func d}

def Ordinary (os : List (Operation d)) : Prop :=
  letI := markedOps (d := d) lay ρ items
  ∀ o ∈ os, ((callee? o.op = none) →
    OpTraceMonotone (B := Step (Acts d)) (σ := TraceState N (unitsOf lay)) o.op) ∧
    (callee? o.op = some .picked →
      OpTracePickMonotone (B := Step (Acts d)) (σ := TraceState N (unitsOf lay)) o.op)

def BlackBoxes (src tgt : Module d) (rename : Func d → Func d) (atCall : ReplacedAt d N (unitsOf lay)) : Prop :=
  ∀ g, (∃ sym, src.func? sym = some g) → g ≠ rename g → ∀ args s args' t, args ⊑ args' → s ⊑ t → atCall g args s args' t →
    traceObservable (fromBody (fun k => (enterBody lay names ρ items surface access src k g args).run s)) ⊑
      traceObservable (fromBody (fun k => (enterBody lay names ρ items surface access tgt k (rename g) args').run t))

/-- Every completed target path of the caller is allowed by its source,
including recursive direct calls, selected calls, and arbitrary reentry
from a suspended declaration. Changed functions supply an observable
body contract only at the entries selected by the caller or world. -/
theorem program_allowed (hooks : CallbackHooksLaws lay ρ items) {Q : Prop}
    (hQ : Q → letI := markedOps (d := d) lay ρ items
      src.HooksDefaultOn₂ (TraceM (Step (Acts d)) (TraceState N (unitsOf lay))) tgt)
    (h293 : Q ∨ ∀ g, (∃ sym, src.func? sym = some g) → g = rename g)
    (guards : Conditions lay names ρ items surface access G atCall gate src tgt rename)
    (tables : Tables access rename src tgt) (decs : ∀ sym ts rs, src.declares sym ts rs = tgt.declares sym ts rs)
    (admit : ∀ ts rs sym, src.callable ts rs sym = true → tgt.callable ts rs sym = true)
    (externs : ∀ sym ts rs, src.externOf? sym ts rs = tgt.externOf? sym ts rs)
    (mono : surface.Monotone) (refl : ∀ vs : List (DVal d), vs ⊑ vs)
    (boxes : BlackBoxes lay names ρ items surface access src tgt rename atCall)
    (eligible : Func d → Prop) (called : ∀ sym g, src.func? sym = some g → eligible g)
    (ordinary : ∀ g, eligible g → ∀ block ∈ g.blocks, Ordinary lay ρ items block.body)
    (fuel : Nat) :
    letI := markedOps (d := d) lay ρ items
    let response := markedResponse (d := d) lay names surface access
    ∀ f, eligible f → ∀ os, Ordinary lay ρ items os → ∀ env env' s t, env.IsRefinedBy env' → s ⊑ t →
      G ⟨f,env,os,s⟩ ⟨f,env',os,t⟩ → ∀ out, (program response tgt fuel f env' os).run t out →
      TAllowedExit Q (fun m => (program response src m f env os).run s) out := by
  letI := markedOps (d := d) lay ρ items
  let response := markedResponse (d := d) lay names surface access
  dsimp only
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro f inF os ops env env' s t environments states paired out path
    by_cases done : out.Done
    case neg => rcases out with ⟨_,_⟩ | ⟨(_ | (⟨_,_⟩ | _)),_,_⟩ <;> first | trivial | exact (done trivial).elim
    match fuel, os with
    | 0, _ =>
      simp only [program,Func.runOps] at path
      cases (TraceM.run_except_pure _ _ _).1 path
      exact done.elim
    | _+1, [] =>
      simp only [program,Func.runOps] at path
      exact (TraceM.run_stuck done.notStuck path).elim
    | n+1, o::os =>
      obtain ⟨step,pick⟩ := ops o List.mem_cons_self
      -- The ops of an unchanged function's entry block, from a guarded pair of entries.
      have entered : ∀ g k, k ≤ n → (∃ sym, src.func? sym = some g) → ∀ ops genv' args',
          g.enter args' = .ok (ops, genv') → ∀ env₁ env₁' s₁ s₁', env₁.IsRefinedBy env₁' → s₁ ⊑ s₁' →
          G ⟨g, env₁, ops, s₁⟩ ⟨g, env₁', ops, s₁'⟩ → ∀ e, (program response tgt k g env₁' ops).run s₁' e →
          TAllowedExit Q (fun m => (program response src m g env₁ ops).run s₁) e := by
        intro g k within ⟨sym,hg⟩ ops genv' args' hen' env₁ env₁' s₁ s₁' hr hs hG e he
        obtain ⟨block,member,_,_,bodyEq⟩ := Func.enter_eq_ok hen'
        cases bodyEq
        exact ih k (by omega) g (called sym g hg) block.body (ordinary g (called sym g hg) _ (List.mem_of_mem_head? member))
          _ _ _ _ hr hs hG e he
      have bodies : ∀ g args a args' b, (∃ sym, src.func? sym = some g) → args ⊑ args' → a ⊑ b →
          EntryFor lay ρ items G atCall rename g args a args' b → ∀ k, k ≤ n → ∀ out,
          (enterBody lay names ρ items surface access tgt k (rename g) args').run b out →
          TAllowed (fun m => (enterBody lay names ρ items surface access src m g args).run a) out := by
        intro g args a args' b found values memory entry k within endState run
        by_cases same : g = rename g
        · rw [← same] at run
          exact entry_allowed response hooks.monotone (fun h => (hQ h).1.func found.choose_spec)
            values memory (entry.1 same)
            (fun ops genv' _ _ _ _ _ _ hen' _ _ hr hs hG e he =>
              entered g k within found ops genv' args' hen' _ _ _ _ hr hs hG e he) run
        · exact fromBody_allowed (boxes g found same args a args' b values memory (entry.2 same)) run
      have tails : ∀ g args a args' b, (∃ sym, src.func? sym = some g) → args ⊑ args' → a ⊑ b →
          g = rename g → TailEntry (Acts d) G g args a args' b → ∀ k, k ≤ n → ∀ out,
          tailRun response tgt g args' b k out → TAllowedExit Q (tailRun response src g args a) out :=
        fun g args a args' b found values memory _ guarded k within out run =>
          tail_entry_allowed response hooks.monotone values memory guarded
            (fun ops genv' _ _ _ _ _ _ hen' _ _ hr hs hG e he =>
              entered g k within found ops genv' args' hen' _ _ _ _ hr hs hG e he) run
      apply frameStep response environments states guards.keeps paired step pick admit (tables.tailCallable)
        (guards.site lay names ρ items surface access tables decs hooks.monotone externs mono refl paired bodies)
        (guards.tailSite lay names ρ items surface access tables hQ h293 paired bodies tails) _ done
        ((head_iff response done.notStuck).1 path)
      · intro c c' matched inG fn block m younger e he
        obtain ⟨g,env₁,body,st⟩ := c
        obtain ⟨g',env₂,body',st'⟩ := c'
        obtain ⟨rfl,rfl,envs,mem⟩ := matched
        dsimp only at fn block
        subst f
        have rest : Ordinary lay ρ items body := by
          rcases block with rfl | ⟨b,hb,rfl⟩
          · exact fun o h => ops o (List.mem_cons_of_mem _ h)
          · exact ordinary _ inF b hb
        exact ih m (by omega) _ inF _ rest _ _ _ _ envs mem inG e he

end Koan.CallbackWorld

namespace Koan.CallInteraction

open Memory

variable {V A N : Type} {w : N → Nat} [DecidableEq N] [HRefinement V V] [HRefinement A A]

theorem fromBody_completed {src tgt : RawRun A N V w} (allowed : ∀ n out, tgt n out → TAllowed src out)
    {out : TOutcome A (V × TraceState N w)} (completed : ¬out.Diverges) (path : traceObservable (fromBody tgt) out) :
    ∃ before, traceObservable (fromBody src) before ∧ before ⊑ out := by
  cases out with
  | ub tr why =>
    obtain ⟨n,t,h,rfl⟩ := path
    obtain ⟨m,r,u,p,refines⟩ := allowed n (.error (why,t)) h
    exact ⟨.ub (Step.actsOf u) r,⟨m,u,p,rfl⟩,refines.getElem?⟩
  | ret tr result =>
    obtain ⟨ys,s⟩ := result
    obtain ⟨n,t,⟨k,h⟩,rfl⟩ := path
    rcases allowed n (.ok (.ok (.ret (ys,k)),t,s)) h with ⟨m,r,u,p,pre⟩ | ⟨m,v,j,u,after,p,vs,trace,state⟩
    · exact ⟨.ub (Step.actsOf u) r,⟨m,u,p,rfl⟩,pre.getElem?⟩
    · exact ⟨.ret (Step.actsOf u) (v,after),⟨m,u,⟨j,p⟩,rfl⟩,trace,vs,state⟩
  | diverge _ | reacts _ => exact (completed trivial).elim

end Koan.CallInteraction

namespace Koan.CallbackWorld

open Memory CallInteraction

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d]
  [DialectCall d] [DialectEffects d] [DialectTrace d] [DialectValidation d]
  [TyRefinement d.Ty] [TyPointers d.Ty] {N : Type} [DecidableEq N]
  (lay : N → MemLayout) (names : Nat → N) (ρ : DialectEffects.Mem d → N) (items : RunItems)
  (surface : Surface d (DialectTrace.Event d) (DialectTrace.Answer d)) (access : Permissions d)
  {G : Guarded d N (unitsOf lay)} {atCall : ReplacedAt d N (unitsOf lay)}
  {gate : PhasesAt d N (unitsOf lay)} {src tgt : Module d} {rename : Func d → Func d}

def fromEntry (M : Module d) (f : Func d) (vals : List (DVal d)) (s : TraceState N (unitsOf lay)) :=
  fromBody (fun k => (enterBody lay names ρ items surface access M k f vals).run s)

/-- Every returned state/value and every UB of a guarded caller is matched
by the source at the full callback protocol, even when the changed
function is entered only indirectly through the world. -/
theorem completed_refines (hooks : CallbackHooksLaws lay ρ items) {f : Func d}
    (h293 : TraceHooksDefaultOn (f :: src.funcs ++ tgt.funcs) ∨
      ∀ g, (∃ sym, src.func? sym = some g) → g = rename g)
    (guards : Conditions lay names ρ items surface access G atCall gate src tgt rename)
    (tables : Tables access rename src tgt) (decs : ∀ sym ts rs, src.declares sym ts rs = tgt.declares sym ts rs)
    (admit : ∀ ts rs sym, src.callable ts rs sym = true → tgt.callable ts rs sym = true)
    (externs : ∀ sym ts rs, src.externOf? sym ts rs = tgt.externOf? sym ts rs)
    (mono : surface.Monotone) (refl : ∀ vs : List (DVal d), vs ⊑ vs)
    (boxes : BlackBoxes lay names ρ items surface access src tgt rename atCall)
    (ordinary : ∀ g, g = f ∨ (∃ sym, src.func? sym = some g) →
      ∀ block ∈ g.blocks, Ordinary lay ρ items block.body)
    {vals vals' : List (DVal d)} {s t : TraceState N (unitsOf lay)} (values : vals ⊑ vals') (states : s ⊑ t)
    (entry : letI := markedOps (d := d) lay ρ items; Entry (Acts d) G f vals s vals' t) {out} (complete : ¬out.Diverges)
    (path : traceObservable (fromEntry lay names ρ items surface access tgt f vals' t) out) :
    ∃ before, traceObservable (fromEntry lay names ρ items surface access src f vals s) before ∧ before ⊑ out := by
  letI := markedOps (d := d) lay ρ items
  apply fromBody_completed _ complete path
  intro n e target
  have hd : (∀ g ∈ f :: src.funcs ++ tgt.funcs,
      g.HooksDefaultAt (TraceM (Step (Acts d)) (TraceState N (unitsOf lay)))) ∨ _ :=
    h293.imp_left fun h => TraceHooksDefaultOn.marked lay ρ items h
  apply entry_allowed (markedResponse (d := d) lay names surface access) hooks.monotone
    (Q := ∀ g ∈ f :: src.funcs ++ tgt.funcs,
      g.HooksDefaultAt (TraceM (Step (Acts d)) (TraceState N (unitsOf lay))))
    (fun h => h f (by simp)) values states entry _ target
  intro body genv' _ _ env _ _ env' entered _ _ hen hstates hg q hq
  obtain ⟨b,hm,_,_,hp⟩ := Func.enter_eq_ok entered
  cases hp
  exact program_allowed lay names ρ items surface access hooks
    (fun h => ⟨fun g hg => h g (by simp [hg]), fun g hg => h g (by simp [hg])⟩) hd
    guards tables decs admit externs
    mono refl boxes
    (fun g => g = f ∨ ∃ sym, src.func? sym = some g) (fun sym _ h => .inr ⟨sym,h⟩) ordinary n f (.inl rfl)
    b.body (ordinary f (.inl rfl) b (List.mem_of_mem_head? hm)) _ _ _ _ hen hstates hg q hq

end Koan.CallbackWorld
