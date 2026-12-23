import Koan.Execution.CallbackDispatches

/-!
# Paths through an instruction

A successful operand lookup can reach a terminator, an ordinary instruction, a call or a tail call. A picked callee can fault or exhaust the budget during target selection. A completed dispatch puts the returned values into the caller’s SSA environment.
-/

namespace Koan.CallInteraction

open Memory

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  {A N : Type} [DecidableEq N] {w : N → Nat} [DialectDenote d (TraceM (Step A) (TraceState N w))]
  (respond : Respond d (TraceM (Step A) (TraceState N w))) (M : Module d)

/-- From the entry of a call instruction, selection may fault or run out of
fuel on its own. Otherwise the program dispatches the selected name and
holds the remainder of this caller until dispatch returns. -/
inductive CallPath (n : Nat) (f : Func d) (env : Env d) (o : Operation d) (os : List (Operation d))
    (args : HVector toType (sig o.op)) (s : TraceState N w) : CompletedEnd d (Step A) (TraceState N w) → Prop
  | invoke {name : Name} {ts : List d.Ty} {vals : HVector toType ts} {k : Nat} {t : List (Step A)}
      {after : TraceState N w} {out} : Func.TCallsAt M o args s n name ts vals k t after →
      (dispatch respond M k name ts vals.toDVals (returnTypes o.op) (siteAttrs o.op) >>= resume respond M k f env o os name).run after out →
      CallPath n f env o os args s (out.after t)
  | fault {why : String} {t : List (Step A)} : callee? o.op = some .picked →
      DialectDenote.pick (m := TraceM (Step A) (TraceState N w)) o.op (M.callable (sig o.op).tail (returnTypes o.op))
        args s (.error (why,t)) → CallPath n f env o os args s (.error (why,t))
  | exhausted {name : Name} {t : List (Step A)} {after : TraceState N w} : callee? o.op = some .picked → n = 0 →
      DialectDenote.pick (m := TraceM (Step A) (TraceState N w)) o.op (M.callable (sig o.op).tail (returnTypes o.op))
        args s (.ok (name,t,after)) → CallPath n f env o os args s (.ok (.ok .fuelExhausted,t,after))

theorem picked_zero {f : Func d} {env : Env d} {o : Operation d} {os : List (Operation d)}
    {args : HVector toType (sig o.op)} (region : o.ownsCoreRegion = false)
    (operands : env.operands (sig o.op) o.operands = .ok args) (nonterm : isTerminator o.op = false)
    (callee : callee? o.op = some .picked) :
    program respond M 1 f env (o::os) =
      (ExceptT.lift (DialectDenote.pick o.op (M.callable (sig o.op).tail (returnTypes o.op)) args) >>=
        fun _ => pure .fuelExhausted) := by
  have ok : (liftExcept (Except.ok (ε := Stuck) args) : ExceptT Stuck (TraceM (Step A) (TraceState N w)) _) = pure args := rfl
  simp only [program,Func.runOps,region,Bool.false_eq_true,ite_false,operands,ok,pure_bind,nonterm,callee]

theorem callPath_iff {n : Nat} {f : Func d} {env : Env d} {o : Operation d} {os : List (Operation d)}
    {args : HVector toType (sig o.op)} {s : TraceState N w} {out : CompletedEnd d (Step A) (TraceState N w)}
    (region : o.ownsCoreRegion = false) (operands : env.operands (sig o.op) o.operands = .ok args)
    (nonterm : isTerminator o.op = false) {callee} (named : callee? o.op = some callee) :
    (program respond M (n+1) f env (o::os)).run s out ↔ CallPath respond M n f env o os args s out := by
  constructor
  · intro path
    cases callee with
    | fixed sym =>
      rw [fixed respond M region operands nonterm named] at path
      simpa only [TraceEnd.after_nil] using CallPath.invoke (.fixed named) path
    | picked =>
      cases n with
      | zero =>
        rw [picked_zero respond M region operands nonterm named] at path
        rcases (TraceM.run_lift_bind _ _ _ _).1 path with ⟨name,t,after,_,sel,fin,rfl⟩ | ⟨why,t,sel,rfl⟩
        · cases (TraceM.run_except_pure _ _ _).1 fin
          simpa only [TraceEnd.after,List.append_nil] using CallPath.exhausted (respond := respond) (M := M)
            (f := f) (env := env) (os := os) named rfl sel
        · exact .fault named sel
      | succ k =>
        rw [picked respond M region operands nonterm named] at path
        rcases (TraceM.run_lift_bind _ _ _ _).1 path with ⟨name,t,after,u,sel,rest,rfl⟩ | ⟨why,t,sel,rfl⟩
        · exact .invoke (.picked named sel) rest
        · exact .fault named sel
  · intro path
    cases path with
    | invoke sel prog => exact selectedPath respond region operands nonterm sel prog
    | fault hc sel =>
      cases n with
      | zero => rw [picked_zero respond M region operands nonterm hc]; exact (TraceM.run_lift_bind _ _ _ _).2 (.inr ⟨_,_,sel,rfl⟩)
      | succ k => rw [picked respond M region operands nonterm hc]; exact (TraceM.run_lift_bind _ _ _ _).2 (.inr ⟨_,_,sel,rfl⟩)
    | exhausted hc zero sel =>
      subst n
      rw [picked_zero respond M region operands nonterm hc]
      exact (TraceM.run_lift_bind _ _ _ _).2 (.inl ⟨_,_,_,_,sel,rfl,by simp [TraceEnd.after]⟩)

end Koan.CallInteraction

namespace Koan.CallInteraction

open Memory

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  {A Mem : Type} [DecidableEq Mem] {unit : Mem → Nat} [DialectDenote d (TraceM (Step A) (TraceState Mem unit))]
  (respond : Respond d (TraceM (Step A) (TraceState Mem unit)))

/-- The immediate control flow of a frame is independent of the handling
of declarations. At each call the selected symbol runs the actual dispatch,
including any other program control transfers before this frame resumes. -/
inductive Head (M : Module d) (n : Nat) (f : Func d) (env : Env d) (o : Operation d)
    (os : List (Operation d)) (s : TraceState Mem unit) :
    TraceEnd (Step A) (TraceState Mem unit) (Except Stuck (Result (List (DVal d) × Nat))) → Prop
  | exitUB {args : HVector toType (sig o.op)} {r : String} {t : List (Step A)} :
      o.ownsCoreRegion = false → env.operands (sig o.op) o.operands = .ok args →
      isTerminator o.op = true → os = [] → callee? o.op = none →
      DialectDenote.exit (m := TraceM (Step A) (TraceState Mem unit)) o.op args s (.error (r, t)) →
      Head M n f env o os s (.error (r, t))
  | ret {args : HVector toType (sig o.op)} {t : List (Step A)} {s' : TraceState Mem unit} :
      o.ownsCoreRegion = false → env.operands (sig o.op) o.operands = .ok args →
      isTerminator o.op = true → os = [] → callee? o.op = none →
      DialectDenote.exit (m := TraceM (Step A) (TraceState Mem unit)) o.op args s (.ok (.ret, t, s')) →
      sig o.op = f.results →
      Head M n f env o os s (.ok (.ok (.ret (args.toDVals, n)), t, s'))
  | goto {args : HVector toType (sig o.op)} {i : Nat} {t : List (Step A)} {s' : TraceState Mem unit}
      {b : Block d} {env₁ : Env d} {e} :
      o.ownsCoreRegion = false → env.operands (sig o.op) o.operands = .ok args →
      isTerminator o.op = true → os = [] → callee? o.op = none →
      DialectDenote.exit (m := TraceM (Step A) (TraceState Mem unit)) o.op args s (.ok (.goto i, t, s')) →
      f.jump env o.succs i = .ok (b, env₁) → (program respond M n f env₁ b.body).run s' e →
      Head M n f env o os s (e.after t)
  | tail {args : HVector toType (sig o.op)} {sym : Name} {ts : List d.Ty} {vals : HVector toType ts}
      {k : Nat} {t : List (Step A)} {s₁ : TraceState Mem unit} {g : Func d} {body : List (Operation d)}
      {genv : Env d} {e} :
      o.ownsCoreRegion = false → env.operands (sig o.op) o.operands = .ok args →
      isTerminator o.op = true → os = [] → Func.TTailsAt M f o args s n sym ts vals k t s₁ →
      M.func? sym = some g → g.results = f.results → g.enter vals.toDVals = .ok (body, genv) →
      (Func.tailBody (program respond M k) g vals.toDVals body).run s₁ e →
      Head M n f env o os s (e.after t)
  | tailFault {args : HVector toType (sig o.op)} {r : String} {t : List (Step A)} :
      o.ownsCoreRegion = false → env.operands (sig o.op) o.operands = .ok args →
      isTerminator o.op = true → os = [] → callee? o.op = some .picked →
      DialectDenote.pick (m := TraceM (Step A) (TraceState Mem unit)) o.op
        (M.tailCallable (sig o.op).tail f.results f.resultAttrsAll) args s (.error (r, t)) →
      Head M n f env o os s (.error (r, t))
  | tailExhausted {args : HVector toType (sig o.op)} {sym : Name} {t : List (Step A)}
      {after : TraceState Mem unit} :
      o.ownsCoreRegion = false → env.operands (sig o.op) o.operands = .ok args →
      isTerminator o.op = true → os = [] → callee? o.op = some .picked → n = 0 →
      DialectDenote.pick (m := TraceM (Step A) (TraceState Mem unit)) o.op
        (M.tailCallable (sig o.op).tail f.results f.resultAttrsAll) args s (.ok (sym, t, after)) →
      Head M n f env o os s (.ok (.ok .fuelExhausted, t, after))
  | denoteUB {args : HVector toType (sig o.op)} {r : String} {t : List (Step A)} :
      o.ownsCoreRegion = false → env.operands (sig o.op) o.operands = .ok args →
      isTerminator o.op = false → callee? o.op = none →
      DialectDenote.denote (m := TraceM (Step A) (TraceState Mem unit)) o.op args s (.error (r, t)) →
      Head M n f env o os s (.error (r, t))
  | denote {args : HVector toType (sig o.op)} {rs : HVector toType (returnTypes o.op)} {t : List (Step A)}
      {s' : TraceState Mem unit} {e} :
      o.ownsCoreRegion = false → env.operands (sig o.op) o.operands = .ok args →
      isTerminator o.op = false → callee? o.op = none →
      DialectDenote.denote (m := TraceM (Step A) (TraceState Mem unit)) o.op args s (.ok (rs, t, s')) →
      (o.results.map (·.1)).length = rs.toDVals.length →
      (program respond M n f ((o.results.map (·.1)).zip rs.toDVals ++ env) os).run s' e →
      Head M n f env o os s (e.after t)
  | call {args : HVector toType (sig o.op)} {target : Callee} {out} :
      o.ownsCoreRegion = false → env.operands (sig o.op) o.operands = .ok args →
      isTerminator o.op = false → callee? o.op = some target →
      CallPath respond M n f env o os args s out → Head M n f env o os s out

theorem head_iff {M : Module d} {n : Nat} {f : Func d} {env : Env d}
    {o : Operation d} {os : List (Operation d)} {s : TraceState Mem unit}
    {e : CompletedEnd d (Step A) (TraceState Mem unit)} (hne : e.NotStuck) :
    (program respond M (n+1) f env (o::os)).run s e ↔ Head respond M n f env o os s e := by
  constructor
  · intro path
    by_cases call : ∃ (args : HVector toType (sig o.op)) (target : Callee), o.ownsCoreRegion = false ∧
        env.operands (sig o.op) o.operands = .ok args ∧ isTerminator o.op = false ∧ callee? o.op = some target
    · obtain ⟨args,c,region,operands,nonterm,callee⟩ := call
      exact .call region operands nonterm callee ((callPath_iff respond M region operands nonterm callee).1 path)
    have h := path
    simp only [program, Func.runOps] at h
    split at h
    · obtain ⟨_, h, _⟩ := (TraceM.run_liftExcept_bind hne).1 h
      cases h
    rename_i hreg
    have hreg' : o.ownsCoreRegion = false := by simpa using hreg
    obtain ⟨args, hargs, h⟩ := (TraceM.run_liftExcept_bind hne).1 h
    split at h
    · rename_i hT
      split at h
      · obtain ⟨_, h, _⟩ := (TraceM.run_liftExcept_bind hne).1 h
        cases h
      rename_i hos
      have hos' : os = [] := by simpa using hos
      split at h
      · rename_i hc
        rcases (TraceM.run_lift_bind _ _ _ _).1 h with ⟨x, t, s', e', hx, h, he⟩ | ⟨r, t, hr, he⟩ <;>
          rw [he]
        · cases x with
          | ret =>
            dsimp only at h
            split at h
            · have h : e' = _ := h
              subst h
              simp only [TraceEnd.after, List.append_nil]
              exact .ret hreg' hargs hT hos' hc hx (by assumption)
            · exact absurd h (TraceM.run_stuck (he ▸ hne).of_after)
          | goto i =>
            dsimp only at h
            obtain ⟨⟨b, env₁⟩, hj, h⟩ :=
              (TraceM.run_liftExcept_bind (he ▸ hne).of_after).1 h
            exact .goto hreg' hargs hT hos' hc hx hj h
        · exact .exitUB hreg' hargs hT hos' hc hr
      · rename_i sym hc
        split at h
        · rename_i g hg
          split at h
          · rename_i hgr
            obtain ⟨⟨body, genv⟩, hen, h⟩ := (TraceM.run_liftExcept_bind hne).1 h
            simpa only [TraceEnd.after_nil] using
              Head.tail (respond := respond) hreg' hargs hT hos' (.fixed hc) hg hgr hen h
          · exact absurd h (TraceM.run_stuck hne)
        · exact absurd h (TraceM.run_stuck hne)
      · rename_i hc
        rcases (TraceM.run_lift_bind _ _ _ _).1 h with ⟨sym, t, s₁, e', hp, h, he⟩ | ⟨r, t, hr, he⟩ <;>
          rw [he]
        · cases n with
          | zero =>
            cases (TraceM.run_except_pure _ _ _).1 h
            simpa only [TraceEnd.after, List.append_nil] using
              Head.tailExhausted (respond := respond) (env := env) hreg' hargs hT hos' hc rfl hp
          | succ n =>
            dsimp only at h
            split at h
            · rename_i g hg
              split at h
              · rename_i hgr
                obtain ⟨⟨body, genv⟩, hen, h⟩ :=
                  (TraceM.run_liftExcept_bind (he ▸ hne).of_after).1 h
                exact .tail hreg' hargs hT hos' (.picked hc hp) hg hgr hen h
              · exact absurd h (TraceM.run_stuck (he ▸ hne).of_after)
            · exact absurd h (TraceM.run_stuck (he ▸ hne).of_after)
        · exact .tailFault hreg' hargs hT hos' hc hr
    · rename_i hT
      have hT' : isTerminator o.op = false := by simpa using hT
      split at h
      · rename_i hc
        rcases (TraceM.run_lift_bind _ _ _ _).1 h with ⟨rs, t, s', e', hrs, h, he⟩ | ⟨r, t, hr, he⟩ <;>
          rw [he]
        · obtain ⟨env₁, hb, h⟩ := (TraceM.run_liftExcept_bind (he ▸ hne).of_after).1 h
          simp only [Env.bind] at hb
          split at hb
          · cases hb
            exact .denote hreg' hargs hT' hc hrs (by assumption) h
          · cases hb
        · exact .denoteUB hreg' hargs hT' hc hr
      · rename_i sym hc
        exact (call ⟨args,_,hreg',hargs,hT',hc⟩).elim
      · rename_i hc
        exact (call ⟨args,_,hreg',hargs,hT',hc⟩).elim
  · intro path
    cases path with
    | call region operands nonterm callee run =>
      exact (callPath_iff respond M region operands nonterm callee).2 run
    | exitUB hreg hargs hT hos hc hx =>
      simp only [program,Func.runOps]
      rw [ite_eq_right (by simp [hreg])]
      refine (TraceM.run_liftExcept_bind hne).2 ⟨_, hargs, ?_⟩
      rw [ite_eq_left hT, ite_eq_right (by simp [hos])]
      simp only [hc]
      exact (TraceM.run_lift_bind _ _ _ _).2 (.inr ⟨_, _, hx, rfl⟩)
    | ret hreg hargs hT hos hc hx hs =>
      simp only [program,Func.runOps]
      rw [ite_eq_right (by simp [hreg])]
      refine (TraceM.run_liftExcept_bind hne).2 ⟨_, hargs, ?_⟩
      rw [ite_eq_left hT, ite_eq_right (by simp [hos])]
      simp only [hc]
      exact (TraceM.run_lift_bind _ _ _ _).2 (.inl ⟨_, _, _, _, hx,
        by dsimp only; rw [ite_eq_left hs]; rfl, by simp [TraceEnd.after]⟩)
    | goto hreg hargs hT hos hc hx hj h =>
      simp only [program,Func.runOps]
      rw [ite_eq_right (by simp [hreg])]
      refine (TraceM.run_liftExcept_bind hne).2 ⟨_, hargs, ?_⟩
      rw [ite_eq_left hT, ite_eq_right (by simp [hos])]
      simp only [hc]
      exact (TraceM.run_lift_bind _ _ _ _).2 (.inl ⟨_, _, _, _, hx,
        (TraceM.run_liftExcept_bind (TraceEnd.NotStuck.of_after hne)).2 ⟨_, hj, h⟩, rfl⟩)
    | tail hreg hargs hT hos ht hg hgr hen hx =>
      simp only [program,Func.runOps]
      rw [ite_eq_right (by simp [hreg])]
      refine (TraceM.run_liftExcept_bind hne).2 ⟨_, hargs, ?_⟩
      rw [ite_eq_left hT, ite_eq_right (by simp [hos])]
      cases ht with
      | fixed hc =>
        simp only [hc, hg, hgr, ite_true]
        rw [TraceEnd.after_nil] at hne ⊢
        exact (TraceM.run_liftExcept_bind hne).2 ⟨_, hen, hx⟩
      | picked hc hp =>
        simp only [hc]
        exact (TraceM.run_lift_bind _ _ _ _).2 (.inl ⟨_, _, _, _, hp,
          by simp only [hg, hgr, ite_true]; exact (TraceM.run_liftExcept_bind hne.of_after).2 ⟨_, hen, hx⟩,
          rfl⟩)
    | tailFault hreg hargs hT hos hc hx =>
      simp only [program,Func.runOps]
      rw [ite_eq_right (by simp [hreg])]
      refine (TraceM.run_liftExcept_bind hne).2 ⟨_, hargs, ?_⟩
      rw [ite_eq_left hT, ite_eq_right (by simp [hos])]
      simp only [hc]
      exact (TraceM.run_lift_bind _ _ _ _).2 (.inr ⟨_, _, hx, rfl⟩)
    | tailExhausted hreg hargs hT hos hc hn hx =>
      subst hn
      simp only [program,Func.runOps]
      rw [ite_eq_right (by simp [hreg])]
      refine (TraceM.run_liftExcept_bind hne).2 ⟨_, hargs, ?_⟩
      rw [ite_eq_left hT, ite_eq_right (by simp [hos])]
      simp only [hc]
      exact (TraceM.run_lift_bind _ _ _ _).2 (.inl ⟨_, _, _, _, hx, rfl, by simp [TraceEnd.after]⟩)
    | denoteUB hreg hargs hT hc hx =>
      simp only [program,Func.runOps]
      rw [ite_eq_right (by simp [hreg])]
      refine (TraceM.run_liftExcept_bind hne).2 ⟨_, hargs, ?_⟩
      rw [ite_eq_right (by simp [hT])]
      simp only [hc]
      exact (TraceM.run_lift_bind _ _ _ _).2 (.inr ⟨_, _, hx, rfl⟩)
    | denote hreg hargs hT hc hx hlen h =>
      simp only [program,Func.runOps]
      rw [ite_eq_right (by simp [hreg])]
      refine (TraceM.run_liftExcept_bind hne).2 ⟨_, hargs, ?_⟩
      rw [ite_eq_right (by simp [hT])]
      simp only [hc]
      exact (TraceM.run_lift_bind _ _ _ _).2 (.inl ⟨_, _, _, _, hx,
        (TraceM.run_liftExcept_bind (TraceEnd.NotStuck.of_after hne)).2
          ⟨_, Env.bind_ok _ _ hlen, h⟩, rfl⟩)

end Koan.CallInteraction
