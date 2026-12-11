import Koan.Execution.TraceObligationLaws
import Koan.Execution.CallRelation
import Koan.Execution.TraceHooks

/-!
# Memory paths before the first world interaction

An external call and a volatile access each stop a run without a world at
a distinct stand-in UB. A memory path that returns or reaches a genuine UB
therefore avoids both rules. When ordinary ops lift their memory rules, the
same choices give a path of
the traced interpreter showing no acts. This applies to individual paths,
including paths through calls, tail calls and frames, regardless of what other paths
through the module show.
-/

namespace Koan

open Memory

variable {N A α β ε : Type} {w : N → Nat}

namespace MemoryTrace

abbrev MemoryMonad (N : Type) (w : N → Nat) := StateT (Memories N w) SetM
abbrev TracedMonad (A N : Type) (w : N → Nat) := TraceM A (TraceState N w)

/-- Every value path and every UB path other than a world-free stand-in
has the same result and memory in the traced computation, showing no acts. -/
structure FollowsMem (x : MemoryMonad N w α) (y : TracedMonad A N w α) : Prop where
  ok : ∀ s a T, x s.mem (.ok (a, T)) → y s (.ok (a, [], {s with mem := T}))
  ub : ∀ s r, ¬ IsWorldStandIn r → x s.mem (.ub r) → y s (.error (r, []))

namespace FollowsMem

theorem liftMem (x : MemoryMonad N w α) : FollowsMem x (TraceM.liftMem (A := A) x) :=
  ⟨fun _ a T h => .inl ⟨a, T, h, rfl⟩, fun _ r _ h => .inr ⟨r, h, rfl⟩⟩

theorem pureVal (a : α) : FollowsMem (N := N) (w := w) (A := A) (pure a) (pure a) :=
  TraceM.liftMem_pure a ▸ liftMem _

theorem bind {x : MemoryMonad N w α} {y : TracedMonad A N w α} (h : FollowsMem x y)
    {f : α → MemoryMonad N w β} {g : α → TracedMonad A N w β} (k : ∀ a, FollowsMem (f a) (g a)) :
    FollowsMem (x >>= f) (y >>= g) := by
  constructor
  · rintro s b T (⟨⟨a, S⟩, hx, hf⟩ | ⟨_, _, he⟩)
    · exact (TraceM.bind_apply ..).2 (.inl ⟨_, [], _, _, h.ok s a S hx,
        (k a).ok { s with mem := S } b T hf, rfl⟩)
    · cases he
  · rintro s r hr (⟨⟨a, S⟩, hx, hf⟩ | ⟨r', hx, he⟩)
    · exact (TraceM.bind_apply ..).2 (.inl ⟨_, [], _, _, h.ok s a S hx,
        (k a).ub { s with mem := S } r hr hf, rfl⟩)
    · cases he
      exact (TraceM.bind_apply ..).2 (.inr ⟨_, [], h.ub s r hr hx, rfl⟩)

abbrev ExceptPath (x : ExceptT ε (MemoryMonad N w) α) (y : ExceptT ε (TracedMonad A N w) α) :=
  FollowsMem x.run y.run

theorem pureExcept (a : α) :
    ExceptPath (N := N) (w := w) (A := A) (ε := ε) (pure a) (pure a) := pureVal (Except.ok (ε := ε) a)

theorem check (e : Except ε α) :
    ExceptPath (N := N) (w := w) (A := A) (ε := ε) (liftExcept e) (liftExcept e) := by
  cases e <;> exact pureVal _

theorem liftExceptT {x : MemoryMonad N w α} {y : TracedMonad A N w α} (h : FollowsMem x y) :
    ExceptPath (ε := ε) (ExceptT.lift x) (ExceptT.lift y) := by
  change FollowsMem (Except.ok <$> x) (Except.ok <$> y)
  rw [map_eq_pure_bind, map_eq_pure_bind]
  exact h.bind fun _ => pureVal _

theorem bindExcept {x : ExceptT ε (MemoryMonad N w) α} {y : ExceptT ε (TracedMonad A N w) α}
    (h : ExceptPath x y) {f : α → ExceptT ε (MemoryMonad N w) β} {g : α → ExceptT ε (TracedMonad A N w) β}
    (k : ∀ a, ExceptPath (f a) (g a)) : ExceptPath (x >>= f) (y >>= g) := by
  apply h.bind
  intro r
  cases r with
  | ok a => exact k a
  | error er => exact pureVal (Except.error (α := β) er)

theorem frame [DecidableEq N] {x : ExceptT ε (MemoryMonad N w) α} {y : ExceptT ε (TracedMonad A N w) α}
    (h : ExceptPath x y) : ExceptPath (inFrame x) (inFrame y) := by
  constructor
  · rintro s a T (⟨⟨v, S⟩, hx, he⟩ | ⟨_, _, he⟩)
    · cases he
      exact ⟨_, h.ok { s with mem := s.mem.enter } v S hx, rfl⟩
    · cases he
  · rintro s r hr (⟨_, _, he⟩ | ⟨_, hx, he⟩)
    · cases he
    · cases he
      exact ⟨_, h.ub { s with mem := s.mem.enter } r hr hx, rfl⟩

theorem tail [DecidableEq N] {x : ExceptT ε (MemoryMonad N w) α} {y : ExceptT ε (TracedMonad A N w) α}
    (h : ExceptPath x y) : ExceptPath (inTail x) (inTail y) :=
  ⟨fun s a T hx => h.ok { s with mem := s.mem.exit.enter } a T hx,
    fun s r hr hx => h.ub { s with mem := s.mem.exit.enter } r hr hx⟩

theorem bindRelation : BindRelation (m := MemoryMonad N w) (n := TracedMonad A N w) FollowsMem :=
  ⟨pureVal, fun h k => bind h k⟩

theorem callWith [DecidableEq N] {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty]
    [DialectSignature d] [DialectDenote d (MemoryMonad N w)] [DialectDenote d (TracedMonad A N w)]
    (hooks : HooksRelated d (m := MemoryMonad N w) (n := TracedMonad A N w) FollowsMem)
    {run : Func d → Env d → List (Operation d) →
      ExceptT Stuck (MemoryMonad N w) (Result (List (DVal d) × Nat))}
    {run' : Func d → Env d → List (Operation d) →
      ExceptT Stuck (TracedMonad A N w) (Result (List (DVal d) × Nat))}
    {g : Func d} {args : List (DVal d)} (h : ∀ g env os, ExceptPath (run g env os) (run' g env os)) :
    ExceptPath (Func.callWith run g args) (Func.callWith run' g args) :=
  Func.callWith_related bindRelation hooks (Q := fun x y => ExceptPath x y)
    ⟨pureExcept, fun h k => bindExcept h k⟩
    check liftExceptT frame h g args

theorem tailBody [DecidableEq N] {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty]
    [DialectSignature d] [DialectDenote d (MemoryMonad N w)] [DialectDenote d (TracedMonad A N w)]
    (hooks : HooksRelated d (m := MemoryMonad N w) (n := TracedMonad A N w) FollowsMem)
    {run : Func d → Env d → List (Operation d) →
      ExceptT Stuck (MemoryMonad N w) (Result (List (DVal d) × Nat))}
    {run' : Func d → Env d → List (Operation d) →
      ExceptT Stuck (TracedMonad A N w) (Result (List (DVal d) × Nat))}
    {g : Func d} {args : List (DVal d)} {body : List (Operation d)}
    (h : ∀ g env os, ExceptPath (run g env os) (run' g env os)) :
    ExceptPath (Func.tailBody run g args body) (Func.tailBody run' g args body) :=
  Func.tailBody_related bindRelation hooks (Q := fun x y => ExceptPath x y)
    ⟨pureExcept, fun h k => bindExcept h k⟩ liftExceptT tail h g args body

theorem external {d : Dialect} [TyDenote d.Ty] (g : Name) (args : List (DVal d))
    (rs : List d.Ty) (y : TracedMonad A N w (List (DVal d))) :
    FollowsMem (DialectExtCall.extCall (m := MemoryMonad N w) g args rs) y := by
  constructor
  · intro s a T h
    cases (extCall_stateT_setM g args rs s.mem _).1 h
  · intro s r hr h
    cases (extCall_stateT_setM g args rs s.mem _).1 h
    exact (hr (.inl rfl)).elim

/-- An operation that always stops at a world-free stand-in imposes no
empty-trace requirement on its actual interaction with a world. -/
theorem standIn (reason : String) (h : IsWorldStandIn reason) (y : TracedMonad A N w α) :
    FollowsMem (MonadUB.ub (m := MemoryMonad N w) reason) y := by
  constructor
  · intro s a T hx
    cases hx
  · intro s r hr hx
    cases hx
    exact (hr h).elim

end FollowsMem

end MemoryTrace

open MemoryTrace

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectEffects d] [DialectMemDenote d] [DialectTrace d] [DecidableEq N]
  (lay : N → MemLayout) (ρ : DialectEffects.Mem d → N) (L : RunItems)

open FollowsMem

/-- Each world-free result other than a stand-in has a matching silent
path for this op. A dialect may give a stand-in op an observable traced rule. -/
def OpFollowsMem (op : d.Op) : Prop :=
  letI := DialectMemDenote.denoteAt (d := d) lay ρ L
  letI := DialectTrace.traceAt (d := d) lay ρ L
  ∀ args : HVector toType (sig op),
    FollowsMem (DialectDenote.denote op args)
        (DialectDenote.denote (m := TracedMonad (DialectTrace.Acts d) N (unitsOf lay)) op args) ∧
    FollowsMem (DialectDenote.exit op args)
        (DialectDenote.exit (m := TracedMonad (DialectTrace.Acts d) N (unitsOf lay)) op args) ∧
    ∀ ok, FollowsMem (DialectDenote.pick op ok args)
        (DialectDenote.pick (m := TracedMonad (DialectTrace.Acts d) N (unitsOf lay)) op ok args)

/-- What a call does at each place of a signature has, for each world-free
result other than a stand-in, a matching silent path. -/
def HooksFollowMem : Prop :=
  letI := DialectMemDenote.denoteAt (d := d) lay ρ L
  letI := DialectTrace.traceAt (d := d) lay ρ L
  HooksRelated d (m := MemoryMonad N (unitsOf lay))
    (n := TracedMonad (DialectTrace.Acts d) N (unitsOf lay)) FollowsMem

omit [DecidableEq d.Ty] [DialectCall d] in
/-- The default hooks have their silent paths. -/
theorem HooksFollowMem.of_default [TraceHooksDefault d] (hd : MemHooksDefault d) :
    HooksFollowMem (d := d) lay ρ L :=
  letI := DialectMemDenote.denoteAt (d := d) lay ρ L
  letI := DialectTrace.traceAt (d := d) lay ρ L
  HooksRelated.of_default bindRelation (hd lay ρ L) (TraceHooksDefault.traceAt lay ρ L)

omit [DecidableEq d.Ty] [DialectCall d] in
theorem OpLiftsMem.follows {op : d.Op} (h : OpLiftsMem lay ρ L op) : OpFollowsMem lay ρ L op :=
  fun args => ⟨(h args).1 ▸ liftMem _, (h args).2.1 ▸ liftMem _, fun ok => (h args).2.2 ok ▸ liftMem _⟩

theorem Func.runOps_followsMem (ops : ∀ op, OpFollowsMem (d := d) lay ρ L op)
    (hooks : HooksFollowMem (d := d) lay ρ L)
    (M : Module d) (fuel : Nat) :
    letI := DialectMemDenote.denoteAt (d := d) lay ρ L
    letI := DialectTrace.traceAt (d := d) lay ρ L
    ∀ f env os, ExceptPath (Func.runOps (m := MemoryMonad N (unitsOf lay)) M fuel f env os)
      (Func.runOps (m := TracedMonad (DialectTrace.Acts d) N (unitsOf lay)) M fuel f env os) := by
  letI := DialectMemDenote.denoteAt (d := d) lay ρ L
  letI := DialectTrace.traceAt (d := d) lay ρ L
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro f env os
    match fuel, os with
    | 0, _ => simp only [Func.runOps]; exact pureExcept _
    | _ + 1, [] => simp only [Func.runOps]; exact check _
    | n + 1, o :: os =>
      simp only [Func.runOps]
      all_goals repeat' first
        | apply pureExcept
        | apply check
        | (apply FollowsMem.callWith hooks; intro _ _ _)
        | (apply FollowsMem.tailBody hooks; intro _ _ _)
        | apply bindExcept; rotate_left; intro _
        | apply liftExceptT
        | apply external
        | exact (ops _ _).1
        | exact (ops _ _).2.1
        | exact (ops _ _).2.2 _
        | exact ih _ (by omega) _ _ _
        | split

theorem Func.run_followsMem (ops : ∀ op, OpFollowsMem (d := d) lay ρ L op)
    (hooks : HooksFollowMem (d := d) lay ρ L)
    (M : Module d) (f : Func d) (args : HVector toType (f.params.map (·.2))) (fuel : Nat) :
    letI := DialectMemDenote.denoteAt (d := d) lay ρ L
    letI := DialectTrace.traceAt (d := d) lay ρ L
    ExceptPath (f.run (m := MemoryMonad N (unitsOf lay)) M args fuel)
      (f.run (m := TracedMonad (DialectTrace.Acts d) N (unitsOf lay)) M args fuel) := by
  letI := DialectMemDenote.denoteAt (d := d) lay ρ L
  letI := DialectTrace.traceAt (d := d) lay ρ L
  simp only [Func.run]
  apply bindExcept (FollowsMem.callWith hooks fun g env body =>
    Func.runOps_followsMem lay ρ L ops hooks M fuel g env body)
  rintro (⟨vs, k⟩ | _) <;> exact pureExcept _

/-- A return or non-stand-in UB of the memory interpreter has an empty-act
path in the observed semantics whenever the dialect's ordinary ops lift
memory. Its traced external-call rule can be arbitrary. -/
theorem Func.traceObservable_of_internalMemEnd (ops : ∀ op, OpFollowsMem (d := d) lay ρ L op)
    (hooks : HooksFollowMem (d := d) lay ρ L)
    (μ : Nat → N) (ar : AddrRule) (M : Module d) (f : Func d)
    (args : HVector toType (f.params.map (·.2))) {fuel : Nat}
    {o : Outcome (End (unitsOf lay) μ ar (List (DVal d)))} (ho : o ≠ .fuelExhausted)
    (hinternal : ∀ r, IsWorldStandIn r → o ≠ .ub r) (h : Run.outcomes (f.memEndRuns lay ρ L μ ar M args fuel) o) :
    traceObservable (f.traceRuns lay ρ L μ ar M args) (.ofOutcome o) := by
  letI := DialectMemDenote.denoteAt (d := d) lay ρ L
  letI := DialectTrace.traceAt (d := d) lay ρ L
  letI := DialectTrace.stepAt (d := d) lay ρ L
  let s := TraceState.init (RunItems.start d lay ρ L)
  have follows := Func.run_followsMem lay ρ L ops hooks M f args fuel
  have erased := congrArg ExceptT.run (Func.run_eraseSteps lay ρ L M f args fuel)
  cases o with
  | fuelExhausted => exact (ho rfl).elim
  | ret v =>
    rcases h with ⟨⟨a, S⟩, ha, he⟩ | ⟨_, _, he⟩
    · have hy := follows.ok s a S ha
      rw [← erased] at hy
      obtain ⟨(⟨_, _⟩ | ⟨a', mt, s'⟩), hx, he'⟩ := hy
      · cases he'
      · simp only [TraceEnd.mapActs, Except.ok.injEq, Prod.mk.injEq] at he'
        obtain ⟨rfl, hmt, rfl⟩ := he'
        rcases a with _ | (vs | _) <;> cases he
        exact ⟨fuel, mt, ⟨_, hx, rfl⟩, hmt.symm⟩
    · cases he
  | ub r =>
    rcases h with ⟨_, _, he⟩ | ⟨_, hr, he⟩ <;> cases he
    have hy := follows.ub s r (fun h => hinternal r h rfl) hr
    rw [← erased] at hy
    obtain ⟨(⟨r', mt⟩ | ⟨_, _, _⟩), hx, he'⟩ := hy
    · simp only [TraceEnd.mapActs, Except.error.injEq, Prod.mk.injEq] at he'
      obtain ⟨rfl, hmt⟩ := he'
      exact ⟨fuel, mt, ⟨_, hx, rfl⟩, hmt.symm⟩
    · cases he'

end Koan
