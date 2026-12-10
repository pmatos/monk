import Koan.Execution.CallbackControl
import Koan.Execution.TraceCallSource
import Koan.Execution.CallbackTails

/-!
# Selecting a call in the caller’s frame

A guarded source call selects the target’s symbol, refining operands and a matching state. The proof then composes the selected callee and the remaining caller, retaining the prefix of any prior undefined behavior. A guarded tail call likewise selects its callee and compares the two callees in the caller's place, once the innermost frame is left.
-/

namespace Koan.CallInteraction

open Memory

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  {A N : Type} [DecidableEq N] {w : N → Nat} [HRefinement A A] [TyRefinement d.Ty]
  [DialectDenote d (TraceM (Step A) (TraceState N w))]
  (respond : Respond d (TraceM (Step A) (TraceState N w))) {src tgt : Module d} {G : Guarded d N w}

omit [TyRefinement d.Ty] in
theorem someUB_selected {n k : Nat} {f : Func d} {env : Env d} {o : Operation d} {os : List (Operation d)}
    {args : HVector toType (sig o.op)} {sym : Name} {ts : List d.Ty} {vals : HVector toType ts}
    {s after : TraceState N w} {t t' v' : List (Step A)}
    (region : o.ownsCoreRegion = false) (operands : env.operands (sig o.op) o.operands = .ok args)
    (nonterm : isTerminator o.op = false) (call : Func.TCallsAt src o args s n sym ts vals k t after)
    (refines : Step.actsOf t ⊑ Step.actsOf t')
    (ub : TSomeUB (fun m => (dispatch respond src m sym ts vals.toDVals (returnTypes o.op)).run after) v') :
    TSomeUB (fun m => (program respond src m f env (o::os)).run s) (t'++v') := by
  obtain ⟨m,r,u,h,pre⟩ := ub
  refine ⟨_,r,t++u,selectedPath (out := .error (r,u)) respond region operands nonterm (call.at m) ?_,?_⟩
  · exact (TraceM.run_except_bind _ _ _ _).2 (.inr (.inr ⟨r,u,h,rfl⟩))
  · rw [Step.actsOf_append,Step.actsOf_append]
    exact pre.append_left refines

/-- Move through a complete call in an unchanged caller. The local
contract compares the selected dispatch, including all its callbacks.
The enclosing guard then chooses the source continuation after the result
bindings, so a later declaration can impose its own handle agreement. -/
theorem matchCaller {n k : Nat} {f : Func d} {env env' : Env d} {o : Operation d} {os : List (Operation d)}
    {args args' : HVector toType (sig o.op)} {sym : Name} {ts : List d.Ty} {vals vals' : HVector toType ts}
    {s t before before' : TraceState N w} {u u' : List (Step A)} {e' : CompletedEnd d (Step A) (TraceState N w)}
    (region : o.ownsCoreRegion = false) (nonterm : isTerminator o.op = false)
    (operands : env.operands (sig o.op) o.operands = .ok args) (operands' : env'.operands (sig o.op) o.operands = .ok args')
    (sel : Func.TCallsAt src o args s n sym ts vals k u before) (sel' : Func.TCallsAt tgt o args' t n sym ts vals' k u' before')
    (tr : Step.actsOf u ⊑ Step.actsOf u') (matchedEnv : env.IsRefinedBy env')
    (hU : src.Unmarked) (guard : Keeps respond src tgt G) (paired : G ⟨f,env,o::os,s⟩ ⟨f,env',o::os,t⟩)
    (localCall : ∀ out, (dispatch respond tgt k sym ts vals'.toDVals (returnTypes o.op)).run before' out →
      TAllowed (fun m => (dispatch respond src m sym ts vals.toDVals (returnTypes o.op)).run before) out)
    (follow : ∀ (c c' : TCfg d N w), c.Matched c' → G c c' → c'.f = f → c'.os = os →
      ∀ m, m ≤ k → ∀ out, (program respond tgt m c'.f c'.env c'.os).run c'.s out →
      TAllowedExit (fun j => (program respond src j c.f c.env c.os).run c.s) out)
    (done : e'.Done) (path : Following respond tgt k f env' o os sym ts vals'.toDVals before' e') :
    TAllowedExit (fun m => (program respond src m f env (o::os)).run s) (e'.after u') := by
  cases path with
  | fault h => exact someUB_selected respond region operands nonterm sel tr (localCall _ h)
  | @returns vs' k' v' after' next' rest ret ty bound next =>
    rcases localCall _ ret with ub | ⟨m,vs,left,v,after,returned,values,trace,state⟩
    · apply Koan.TAllowedExit.of_someUB
      obtain ⟨j,r,trace,path,refines⟩ := someUB_selected (f := f) (os := os) respond region operands nonterm sel tr ub
      refine ⟨j,r,trace,path,?_⟩
      rw [TraceEnd.trace_after,TraceEnd.trace_after,← List.append_assoc,Step.actsOf_append]
      exact refines.append_right _
    · have hty := (DVals.types_eq_of_isRefinedBy values).trans ty
      simp only [Env.bind] at bound
      split at bound
      · rename_i lens
        cases bound
        have len := lens.trans (DVals.length_eq_of_isRefinedBy values).symm
        have both : Step.actsOf (u++v) ⊑ Step.actsOf (u'++v') := by
          rw [Step.actsOf_append,Step.actsOf_append]
          exact List.IsRefinedBy.append tr trace
        rw [TraceEnd.after_after]
        apply guard.advance respond src tgt G hU paired (.returned region operands' nonterm sel' ret ty (Env.bind_ok _ _ lens))
        · exact ⟨_,_,_,.returned region operands nonterm sel returned hty (Env.bind_ok _ _ len),
            ⟨rfl,rfl,matchedEnv.zip_append _ values,state⟩,both⟩
        · intro c hm hc
          exact follow c _ hm hc rfl rfl _ (Nat.min_le_right _ _) _ next
      · cases bound

end Koan.CallInteraction

namespace Koan.CallInteraction

open Memory

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  {A N : Type} [DecidableEq N] {w : N → Nat} [HRefinement A A] [TyRefinement d.Ty]
  [DialectDenote d (TraceM (Step A) (TraceState N w))]
  (respond : Respond d (TraceM (Step A) (TraceState N w))) {src tgt : Module d} {G : Guarded d N w}

/-- A successful fixed or selected lookup gives the source's typed operands,
the state reached by selection, and the same function or declaration name. -/
def Selected {o : Operation d} {ts : List d.Ty} (M : Module d) (args : HVector toType (sig o.op))
    (s : TraceState N w) (n k : Nat) (sym : Name) (vals vals' : HVector toType ts) (u u' : List (Step A))
    (before before' : TraceState N w) : Prop :=
  Func.TCallsAt M o args s n sym ts vals k u before ∧ vals.Forall₂ TyRefinement.IsRefinedBy vals' ∧ u ⊑ u' ∧ before ⊑ before'

/-- The selected call's local contract. The caller proof derives it from
program entry guards and the suspended declaration exchange; it only
compares what this dispatch actually returns or where it faults. -/
def Site (src tgt : Module d) (n : Nat) (env env' : Env d) (o : Operation d) (s s' : TraceState N w) : Prop :=
  ∀ (args args' : HVector toType (sig o.op)), env.operands (sig o.op) o.operands = .ok args →
    env'.operands (sig o.op) o.operands = .ok args' → o.ownsCoreRegion = false → isTerminator o.op = false →
    ∀ k sym ts (vs' : HVector toType ts) (u' : List (Step A)) before', Func.TCallsAt tgt o args' s' n sym ts vs' k u' before' →
    (∃ vs u before, Selected src args s n k sym vs vs' u u' before before') →
    ∃ vs u before, Selected src args s n k sym vs vs' u u' before before' ∧
      ∀ out, (dispatch respond tgt k sym ts vs'.toDVals (returnTypes o.op)).run before' out →
        TAllowed (fun m => (dispatch respond src m sym ts vs.toDVals (returnTypes o.op)).run before) out

theorem frameStep [HooksDefault d (TraceM (Step A) (TraceState N w))]
    {n : Nat} {f : Func d} {env env' : Env d} {o : Operation d} {os : List (Operation d)}
    {s s' : TraceState N w} {e' : CompletedEnd d (Step A) (TraceState N w)}
    (henv : env.IsRefinedBy env') (hS : s ⊑ s') (Gnext : Keeps respond src tgt G)
    (hGc : G ⟨f,env,o::os,s⟩ ⟨f,env',o::os,s'⟩)
    (hmo : callee? o.op = none → OpTraceMonotone (B := Step A) (σ := TraceState N w) o.op)
    (hpick : callee? o.op = some .picked → OpTracePickMonotone (B := Step A) (σ := TraceState N w) o.op)
    (admit : ∀ ts rs x, src.callable ts rs x = true → tgt.callable ts rs x = true)
    (tailAdmit : ∀ ts rs as x, src.tailCallable ts rs as x = true → tgt.tailCallable ts rs as x = true)
    (hU : src.Unmarked) (site : Site respond src tgt n env env' o s s') (tailSite : TailSite respond src tgt n f env env' o s s')
    (follow : ∀ c c' : TCfg d N w, c.Matched c' → G c c' → c'.f = f →
      (c'.os = os ∨ ∃ b ∈ f.blocks, c'.os = b.body) → ∀ m, m ≤ n → ∀ out,
      (program respond tgt m c'.f c'.env c'.os).run c'.s out →
      TAllowedExit (fun j => (program respond src j c.f c.env c.os).run c.s) out)
    (hd : e'.Done) (path : Head respond tgt n f env' o os s' e') :
    TAllowedExit (fun m => (program respond src m f env (o::os)).run s) e' := by
  have early : ∀ {r : String} {u : List (Step A)}, Head respond src 0 f env o os s (.error (r,u)) →
      List.IsRefinedPrefix u e'.trace → TAllowedExit (fun m => (program respond src m f env (o::os)).run s) e' :=
    fun h hp => Koan.TAllowedExit.of_someUB ⟨1,_,_,(head_iff respond (TraceEnd.notStuck_error _ _)).2 h,Step.actsOf_isRefinedPrefix hp⟩
  have go : ∀ {c' : TCfg d N w} {u' : List (Step A)} {F'} {q},
      Next respond tgt ⟨f,env',o::os,s'⟩ c' u' F' → c'.f = f → (c'.os = os ∨ ∃ b ∈ f.blocks, c'.os = b.body) →
      (program respond tgt n c'.f c'.env c'.os).run c'.s q →
      (∃ c u F, Next respond src ⟨f,env,o::os,s⟩ c u F ∧ c.Matched c' ∧ Step.actsOf u ⊑ Step.actsOf u') →
      TAllowedExit (fun m => (program respond src m f env (o::os)).run s) (q.after u') :=
    fun edge fn block tail candidate => Gnext.advance respond src tgt G hU hGc edge candidate
      (fun c hm hg => follow c _ hm hg fn block n (Nat.le_refl _) _ tail)
  cases path with
  | exitUB hreg hargs' hT hos hc hx =>
    obtain ⟨args, hargs, hr⟩ := henv.operands hargs'
    obtain ⟨e₀, he₀, hle⟩ := (hmo hc args _ hr).2 hT s s' hS _ hx
    rcases e₀ with ⟨r₀, t₀⟩ | ⟨_, _, _⟩
    · exact early (.exitUB hreg hargs hT hos hc he₀) hle
    · exact hle.elim
  | ret hreg hargs' hT hos hc hx hs =>
    obtain ⟨args, hargs, hr⟩ := henv.operands hargs'
    obtain ⟨e₀, he₀, hle⟩ := (hmo hc args _ hr).2 hT s s' hS _ hx
    rcases e₀ with ⟨r₀, t₀⟩ | ⟨x, t₀, s₀⟩
    · exact early (.exitUB hreg hargs hT hos hc he₀) hle
    · obtain ⟨rfl, ht, hs₀⟩ := hle
      exact .inr ⟨1, _, 0, t₀, s₀, (head_iff respond (TraceEnd.notStuck_ok _ _ _)).2
        (.ret hreg hargs hT hos hc he₀ hs), HVector.toDVals_isRefinedBy hr,
        Step.actsOf_isRefinedBy ht, TraceState.IsRefinedBy.exit hs₀⟩
  | goto hreg hargs' hT hos hc hx hj he =>
    obtain ⟨args, hargs, hr⟩ := henv.operands hargs'
    obtain ⟨e₀, he₀, hle⟩ := (hmo hc args _ hr).2 hT s s' hS _ hx
    rcases e₀ with ⟨r₀, t₀⟩ | ⟨x, t₀, s₀⟩
    · refine early (.exitUB hreg hargs hT hos hc he₀) ?_
      rw [TraceEnd.trace_after]
      exact hle.append_right _
    · obtain ⟨rfl, ht, hs₀⟩ := hle
      obtain ⟨env₁, hj₁, henv₁⟩ := henv.jump hj
      exact go (.goto hreg hargs' hT hos hc hx hj) rfl (.inr ⟨_,(by obtain ⟨_,_,_,hb,_⟩ := Func.jump_eq_ok hj; exact (Func.block?_some hb).1),rfl⟩) he
        ⟨_, t₀, 1, .goto hreg hargs hT hos hc he₀ hj₁, ⟨rfl, rfl, henv₁, hs₀⟩,
          Step.actsOf_isRefinedBy ht⟩
  | tail hreg hargs' hT hos ht' hg' hgr' hen' hx =>
    obtain ⟨args, hargs, hr⟩ := henv.operands hargs'
    rcases ht'.source hr hS (tailAdmit _ _ _) hpick with candidate | ⟨picked, r, u, h, pre⟩
    · obtain ⟨vs, u, before, g, ⟨sel, -, tr, -⟩, hg, hgr, allowed⟩ :=
        tailSite args _ hargs hargs' hreg hT _ _ _ _ _ _ ht' _ hg' hgr' candidate
      exact tail_allowed respond hreg hargs hT hos sel hg hgr (Step.actsOf_isRefinedBy tr)
        (allowed _ (tail_enter respond hen' hd.of_after.notStuck hx))
    · apply early (.tailFault hreg hargs hT hos picked h)
      rw [TraceEnd.trace_after]
      exact pre.append_right _
  | tailFault hreg hargs' hT hos hc hx =>
    obtain ⟨args, hargs, hr⟩ := henv.operands hargs'
    obtain ⟨z, hz, rel⟩ := hpick hc _ _ (tailAdmit _ _ _) args _ hr s s' hS _ hx
    rcases z with ⟨r, u⟩ | ⟨_, _, _⟩
    · exact early (.tailFault hreg hargs hT hos hc hz) rel
    · exact rel.elim
  | tailExhausted => exact hd.elim
  | denoteUB hreg hargs' hT hc hx =>
    obtain ⟨args, hargs, hr⟩ := henv.operands hargs'
    obtain ⟨e₀, he₀, hle⟩ := (hmo hc args _ hr).1 hT s s' hS trivial _ hx
    rcases e₀ with ⟨r₀, t₀⟩ | ⟨_, _, _⟩
    · exact early (.denoteUB hreg hargs hT hc he₀) hle
    · exact hle.elim
  | denote hreg hargs' hT hc hx hlen' he =>
    obtain ⟨args, hargs, hr⟩ := henv.operands hargs'
    obtain ⟨e₀, he₀, hle⟩ := (hmo hc args _ hr).1 hT s s' hS trivial _ hx
    rcases e₀ with ⟨r₀, t₀⟩ | ⟨rs, t₀, s₀⟩
    · refine early (.denoteUB hreg hargs hT hc he₀) ?_
      rw [TraceEnd.trace_after]
      exact hle.append_right _
    · obtain ⟨hrs, ht, hs₀⟩ := hle
      have hvs := HVector.toDVals_isRefinedBy hrs
      have hlen := hlen'.trans (DVals.length_eq_of_isRefinedBy hvs).symm
      exact go (.denote hreg hargs' hT hc hx hlen') rfl (.inl rfl) he
        ⟨_, t₀, 1, .denote hreg hargs hT hc he₀ hlen, ⟨rfl, rfl, henv.zip_append _ hvs, hs₀⟩,
          Step.actsOf_isRefinedBy ht⟩
  | call region operands' nonterm named call =>
    obtain ⟨args,operands,refined⟩ := henv.operands operands'
    cases call with
    | fault picked failed =>
      obtain ⟨z,hz,rel⟩ := hpick picked _ _ (admit _ _) args _ refined s s' hS _ failed
      rcases z with ⟨r,u⟩ | ⟨_,_,_⟩
      · exact early (.call region operands nonterm picked (.fault picked hz)) rel
      · exact rel.elim
    | exhausted _ _ _ => exact hd.elim
    | @invoke sym ts vals' k u' before' out select tail =>
      rcases select.source refined hS admit hpick with candidate | ⟨picked,r,u,h,pre⟩
      · obtain ⟨vals,u,before,⟨sel,_,tr,_⟩,localCall⟩ := site args _ operands operands' region nonterm k sym ts vals' u' before' select candidate
        exact matchCaller respond region nonterm operands operands' sel select (Step.actsOf_isRefinedBy tr) henv
          hU Gnext hGc localCall
          (fun c c' hm hg fn ops m le q hq => follow c c' hm hg fn (.inl ops) m (Nat.le_trans le select.le.1) q hq)
          hd.of_after ((following_iff respond tgt hd.of_after).1 tail)
      · apply early (.call region operands nonterm picked (.fault picked h))
        rw [TraceEnd.trace_after]
        exact pre.append_right _

end Koan.CallInteraction

namespace Koan.CallInteraction

open Memory

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  {A N : Type} [DecidableEq N] {w : N → Nat} [HRefinement A A] [TyRefinement d.Ty]
  [DialectDenote d (TraceM (Step A) (TraceState N w))]
  (respond : Respond d (TraceM (Step A) (TraceState N w))) {src tgt : Module d}

/-- Guard unchanged function entries at the actual SSA and frame states.
A replaced function has its own local body-refinement contract. -/
def Entry (G : Guarded d N w) (g : Func d) (vs : List (DVal d)) (s : TraceState N w)
    (vs' : List (DVal d)) (t : TraceState N w) : Prop :=
  ∀ ops env env', g.enter vs = .ok (ops,env) → g.enter vs' = .ok (ops,env') →
    G ⟨g,env,ops,{s with mem := s.mem.enter}⟩ ⟨g,env',ops,{t with mem := t.mem.enter}⟩

omit [HRefinement A A] [TyRefinement d.Ty] in
/-- Runs under a successful entry and its own frame have exactly the
underlying path, with the frame left on every stateful outcome, when the
hooks are the defaults. -/
theorem enter_iff [HooksDefault d (TraceM (Step A) (TraceState N w))] {mod : Module d} {n : Nat}
    {g : Func d} {vs : List (DVal d)} {s : TraceState N w}
    {out : CompletedEnd d (Step A) (TraceState N w)} (h : out.NotStuck) :
    (enter respond mod n g vs).run s out ↔ ∃ ops env e,
      g.enter vs = .ok (ops,env) ∧ (program respond mod n g env ops).run {s with mem := s.mem.enter} e ∧
      out = e.map (fun r => (r.1,r.2.1,{r.2.2 with mem := r.2.2.mem.exit})) := by
  constructor
  · intro path
    obtain ⟨⟨ops,env⟩,hen,body⟩ := (Func.callWith_traceRun h).1 path
    obtain ⟨e,he,rfl⟩ := (Func.callBody_traceRun_default hen).1 body
    exact ⟨ops,env,e,hen,he,rfl⟩
  · rintro ⟨ops,env,e,hen,he,rfl⟩
    exact (Func.callWith_traceRun h).2 ⟨_,hen,(Func.callBody_traceRun_default hen).2 ⟨_,he,rfl⟩⟩

theorem entry_allowed [HooksDefault d (TraceM (Step A) (TraceState N w))]
    {G : Guarded d N w} {g : Func d} {vs vs' : List (DVal d)} {s t : TraceState N w}
    (values : vs ⊑ vs') (states : s ⊑ t) (guarded : Entry G g vs s vs' t) {n : Nat}
    (body : ∀ ops env env', g.enter vs = .ok (ops,env) → g.enter vs' = .ok (ops,env') →
      env.IsRefinedBy env' → {s with mem := s.mem.enter} ⊑ {t with mem := t.mem.enter} →
      G ⟨g,env,ops,{s with mem := s.mem.enter}⟩ ⟨g,env',ops,{t with mem := t.mem.enter}⟩ →
      ∀ e, (program respond tgt n g env' ops).run {t with mem := t.mem.enter} e →
        TAllowedExit (fun k => (program respond src k g env ops).run {s with mem := s.mem.enter}) e)
    {out : CompletedEnd d (Step A) (TraceState N w)} (path : (enter respond tgt n g vs').run t out) :
    TAllowed (fun k => (enter respond src k g vs).run s) out := by
  by_cases completed : out.Done
  case neg => rcases out with ⟨_,_⟩ | ⟨(_ | (⟨_,_⟩ | _)),_,_⟩ <;> first | trivial | exact (completed trivial).elim
  obtain ⟨ops,env',e,hen',raw,rfl⟩ := (enter_iff respond completed.notStuck).1 path
  obtain ⟨env,hen,hr⟩ := Func.enter_isRefinedBy values hen'
  have allowed := body ops env env' hen hen' hr (TraceState.IsRefinedBy.enter states) (guarded _ _ _ hen hen') e raw
  have ub : ∀ {u'}, TSomeUB (fun k => (program respond src k g env ops).run {s with mem := s.mem.enter}) u' →
      TSomeUB (fun k => (enter respond src k g vs).run s) u' := by
    rintro u' ⟨k,r,u,h,pre⟩
    exact ⟨k,r,u,(enter_iff respond (TraceEnd.notStuck_error _ _)).2 ⟨ops,env,.error (r,u),hen,h,rfl⟩,pre⟩
  rcases e with ⟨_,_⟩ | ⟨(_ | (⟨_,_⟩ | _)),_,_⟩
  · exact ub allowed
  · trivial
  · rcases allowed with early | ⟨k,vs₀,i,u,l,ret,v,p,st⟩
    · exact .inl (ub early)
    · exact .inr ⟨k,vs₀,i,u,_,(enter_iff respond (TraceEnd.notStuck_ok _ _ _)).2 ⟨ops,env,_,hen,ret,rfl⟩,
        v,p,st⟩
  · trivial

end Koan.CallInteraction
