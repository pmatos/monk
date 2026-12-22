import Koan.Execution.CallbackInstructions
import Koan.Execution.TraceGuard

/-!
# Matching one continuation

The relation follows program control after a jump, an ordinary operation or a completed call. The guard selects one source continuation with refining state and acts whenever such a continuation exists. This admits nondeterministic operations before calls. A caller’s paths are compared once the innermost frame is left, since a tail call’s callee keeps its frame for the call that began the chain to leave.
-/

namespace Koan.CallInteraction

open Memory

variable {A Mem : Type} {unit : Mem → Nat} [DecidableEq Mem]
  {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d (TraceM (Step A) (TraceState Mem unit))]
  (respond : Respond d (TraceM (Step A) (TraceState Mem unit)))

/-- A transition to the next program point in this caller. The call edge
includes the entire actual dispatched body or declaration exchange. -/
inductive Next (M : Module d) : TCfg d Mem unit → TCfg d Mem unit → List (Step A) → Nat → Prop
  | denote {f : Func d} {env : Env d} {o : Operation d} {os : List (Operation d)}
      {s s₁ : TraceState Mem unit} {args : HVector toType (sig o.op)}
      {rs : HVector toType (returnTypes o.op)} {t : List (Step A)} :
      o.ownsCoreRegion = false → env.operands (sig o.op) o.operands = .ok args →
      isTerminator o.op = false → callee? o.op = none →
      DialectDenote.denote (m := TraceM (Step A) (TraceState Mem unit)) o.op args s (.ok (rs, t, s₁)) →
      (o.results.map (·.1)).length = rs.toDVals.length →
      Next M ⟨f, env, o :: os, s⟩ ⟨f, (o.results.map (·.1)).zip rs.toDVals ++ env, os, s₁⟩ t 1
  | goto {f : Func d} {env env₁ : Env d} {o : Operation d} {os : List (Operation d)}
      {s s₁ : TraceState Mem unit} {args : HVector toType (sig o.op)} {i : Nat} {t : List (Step A)}
      {b : Block d} :
      o.ownsCoreRegion = false → env.operands (sig o.op) o.operands = .ok args →
      isTerminator o.op = true → os = [] → callee? o.op = none →
      DialectDenote.exit (m := TraceM (Step A) (TraceState Mem unit)) o.op args s (.ok (.goto i, t, s₁)) →
      f.jump env o.succs i = .ok (b, env₁) →
      Next M ⟨f, env, o :: os, s⟩ ⟨f, env₁, b.body, s₁⟩ t 1
  | returned {f : Func d} {env next : Env d} {o : Operation d} {os : List (Operation d)}
      {s before after : TraceState Mem unit} {args : HVector toType (sig o.op)} {n k : Nat} {sym : Name}
      {ts : List d.Ty} {vals : HVector toType ts} {selected : List (Step A)} {budget left : Nat}
      {vs : List (DVal d)} {t : List (Step A)} :
      o.ownsCoreRegion = false → env.operands (sig o.op) o.operands = .ok args → isTerminator o.op = false →
      Func.TCallsAt M o args s n sym ts vals k selected before →
      (dispatch respond M budget sym ts vals.toDVals (returnTypes o.op)).run before (.ok (.ok (.ret (vs,left)),t,after)) →
      vs.map (·.1) = returnTypes o.op →
      env.bind (o.results.map (·.1)) vs "an op names a number of results other than it gives" = .ok next →
      Next M ⟨f,env,o::os,s⟩ ⟨f,next,os,after⟩ (selected++t) (n-k+budget+1)

variable [HRefinement A A] [TyRefinement d.Ty]

theorem Next.allowed {M : Module d} {c c₁ : TCfg d Mem unit} {t t' : List (Step A)} {steps : Nat}
    (hU : M.Unmarked) (edge : Next respond M c c₁ t steps) (refines : Step.actsOf t ⊑ Step.actsOf t')
    {out : CompletedEnd d (Step A) (TraceState Mem unit)}
    (rest : TAllowedExit (HooksDefault d (TraceM (Step A) (TraceState Mem unit))) (fun m => (program respond M m c₁.f c₁.env c₁.os).run c₁.s) out) :
    TAllowedExit (HooksDefault d (TraceM (Step A) (TraceState Mem unit))) (fun m => (program respond M m c.f c.env c.os).run c.s) (out.after t') := by
  cases edge with
  | denote reg args nonterm callee op len =>
    refine Koan.TAllowedExit.of_step (N₀ := 0) (k := 0) refines (fun m x done hx => ?_) rest
    rw [TraceEnd.addLeft_zero,Nat.zero_add]
    exact (head_iff respond done.notStuck.after).2 (.denote reg args nonterm callee op len hx)
  | goto reg args term empty callee op jump =>
    refine Koan.TAllowedExit.of_step (N₀ := 0) (k := 0) refines (fun m x done hx => ?_) rest
    rw [TraceEnd.addLeft_zero,Nat.zero_add]
    exact (head_iff respond done.notStuck.after).2 (.goto reg args term empty callee op jump hx)
  | @returned f env next o os s before after args n k sym ts vals selected budget left vs t reg operands nonterm sel ret types bind =>
    refine Koan.TAllowedExit.of_step (N₀ := n-k+budget) (k := min left budget) refines (fun m x done hx => ?_) rest
    have hr := dispatch_up respond M m budget sym ts vals.toDVals (returnTypes o.op) hU before _ ret
      (by trivial)
    have hc := sel.at (budget+m)
    have ht := runOps_up (min left budget) respond M hU m f next os after x hx done
    have same : min (left+m) (budget+m) = m+min left budget := by omega
    rw [← TraceEnd.after_after,show n-k+budget+m+1 = budget+m+(n-k)+1 by omega]
    apply selectedPath respond reg operands nonterm hc
    apply (TraceM.run_except_bind _ _ _ _).2
    refine .inl ⟨.ret (vs,left+m),t,after,_,hr,?_,rfl⟩
    rw [resume_ret respond M _ _ _ _ next _ _ _ _ types bind,same]
    exact ht

end Koan.CallInteraction

namespace Koan.CallInteraction

open Memory

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  {A N : Type} [DecidableEq N] {w : N → Nat} [DialectDenote d (TraceM (Step A) (TraceState N w))]
  (respond : Respond d (TraceM (Step A) (TraceState N w))) (M : Module d)

/-- A completed call faults before returning control, or binds its actual
values and then continues in the same frame at the remaining budget. -/
inductive Following (n : Nat) (f : Func d) (env : Env d) (o : Operation d) (os : List (Operation d))
    (name : Name) (types : List d.Ty) (vals : List (DVal d)) (s : TraceState N w) :
    CompletedEnd d (Step A) (TraceState N w) → Prop
  | fault {r u} : (dispatch respond M n name types vals (returnTypes o.op)).run s (.error (r,u)) →
      Following n f env o os name types vals s (.error (r,u))
  | returns {vs k u after next out} : (dispatch respond M n name types vals (returnTypes o.op)).run s (.ok (.ok (.ret (vs,k)),u,after)) →
      vs.map (·.1) = returnTypes o.op →
      env.bind (o.results.map (·.1)) vs "an op names a number of results other than it gives" = .ok next →
      (program respond M (min k n) f next os).run after out →
      Following n f env o os name types vals s (out.after u)

theorem following_iff {n : Nat} {f : Func d} {env : Env d} {o : Operation d} {os : List (Operation d)}
    {name : Name} {types : List d.Ty} {vals : List (DVal d)} {s : TraceState N w}
    {out : CompletedEnd d (Step A) (TraceState N w)} (done : out.Done) :
    (dispatch respond M n name types vals (returnTypes o.op) >>= resume respond M n f env o os name).run s out ↔
      Following respond M n f env o os name types vals s out := by
  constructor
  · intro h
    rcases (TraceM.run_except_bind _ _ _ _).1 h with ⟨r,u,after,t,hr,rest,rfl⟩ | ⟨_,_,_,_,rfl⟩ | ⟨r,u,errPath,rfl⟩
    · rcases r with ⟨vs,k⟩ | _
      · simp only [resume] at rest
        split at rest
        · rename_i ty
          obtain ⟨next,hb,hrun⟩ := (TraceM.run_liftExcept_bind done.of_after.notStuck).1 rest
          exact .returns hr ty hb hrun
        · split at rest <;> exact absurd rest (TraceM.run_stuck done.of_after.notStuck)
      · cases (TraceM.run_except_pure _ _ _).1 rest
        exact done.of_after.elim
    · exact done.elim
    · exact .fault errPath
  · intro h
    cases h with
    | fault h => exact (TraceM.run_except_bind _ _ _ _).2 (.inr (.inr ⟨_,_,h,rfl⟩))
    | returns ret types bound rest =>
      apply (TraceM.run_except_bind _ _ _ _).2
      refine .inl ⟨_,_,_,_,ret,?_,rfl⟩
      rw [resume_ret respond M _ _ _ _ _ _ _ _ _ types bound]
      exact rest

end Koan.CallInteraction

namespace Koan.CallInteraction

open Memory

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  {A N : Type} [DecidableEq N] {w : N → Nat} [HRefinement A A] [TyRefinement d.Ty]
  [DialectDenote d (TraceM (Step A) (TraceState N w))]

abbrev Guarded (d : Dialect) [TyDenote d.Ty] [DialectSignature d] (N : Type) (w : N → Nat) := TCfg d N w → TCfg d N w → Prop

variable (respond : Respond d (TraceM (Step A) (TraceState N w))) (src tgt : Module d) (G : Guarded d N w)

/-- Pick one matching source continuation when at least one exists. A
selected source can reach a different frozen value than another source
path from the same call. The condition places no obligation on that other path. -/
def Keeps : Prop := ∀ {c c' c₁' : TCfg d N w} {u' : List (Step A)} {F'}, G c c' →
  Next respond tgt c' c₁' u' F' →
  (∃ c₁ u F, Next respond src c c₁ u F ∧ c₁.Matched c₁' ∧ Step.actsOf u ⊑ Step.actsOf u') →
  ∃ c₁ u F, Next respond src c c₁ u F ∧ c₁.Matched c₁' ∧ Step.actsOf u ⊑ Step.actsOf u' ∧ G c₁ c₁'

theorem Keeps.advance (hU : src.Unmarked) (guard : Keeps respond src tgt G) {c c' c₁' : TCfg d N w} (paired : G c c')
    {u' : List (Step A)} {F'} (target : Next respond tgt c' c₁' u' F')
    (source : ∃ c₁ u F, Next respond src c c₁ u F ∧ c₁.Matched c₁' ∧ Step.actsOf u ⊑ Step.actsOf u')
    {out : CompletedEnd d (Step A) (TraceState N w)}
    (follow : ∀ c₁ : TCfg d N w, c₁.Matched c₁' → G c₁ c₁' →
      TAllowedExit (HooksDefault d (TraceM (Step A) (TraceState N w))) (fun n => (program respond src n c₁.f c₁.env c₁.os).run c₁.s) out) :
    TAllowedExit (HooksDefault d (TraceM (Step A) (TraceState N w))) (fun n => (program respond src n c.f c.env c.os).run c.s) (out.after u') := by
  obtain ⟨c₁,_,_,edge,matchAt,trace,selected⟩ := guard paired target source
  exact edge.allowed respond hU trace (follow c₁ matchAt selected)

theorem Keeps.eq (refl : ∀ {ty : d.Ty} (v : ⟦ty⟧), TyRefinement.IsRefinedBy v v) (acts : ∀ a : A, a ⊑ a) :
    Keeps respond src src (fun c c' => c = c') := by
  rintro c c' c₁' t' F' rfl edge _
  exact ⟨c₁',t',F',edge,⟨rfl,rfl,Env.isRefinedBy_refl refl _,TraceState.isRefinedBy_refl _⟩,
    List.isRefinedBy_refl acts _,rfl⟩

end Koan.CallInteraction
