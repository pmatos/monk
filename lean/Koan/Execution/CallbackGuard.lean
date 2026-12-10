import Koan.Execution.CallbackContracts
import Koan.Execution.CallbackMoves

/-!
# Guards on pairs of configurations of a run with callbacks

Divergence through callbacks follows a run move by move
(`Koan.Execution.CallbackBranch`). At each move the source's path is the
one the proof picks, and whether it refines the target's depends on the
path: at a declaration the two runs must let the same handles escape, in
the same order. So the following proof carries a _guard_, a set of pairs
of configurations, the source's first (`CCfg.Guard`).

A pair of frames is guarded when they run the same ops of the same
function from an environment and a traced state that the target's refine,
and when the frames are paired by the guard `G` that `Conditions` carries.
A pair of waiting declarations is guarded when they are the same suspended
call of the same declaration, with an environment that the target's
refines, at phases that the per-phase `gate` of `Conditions` relates. No
pair of a frame and a waiting declaration is guarded.

The guard is the configuration half of `Conditions`
(`Koan.CallbackWorld.Conditions`): its frame pairs are `G`'s, its waiting
pairs are the gate's, and a call or tail call that enters an unchanged
function continues in `G` (`Conditions.select`, `Conditions.tailSelect`).
The world's requests and returns are the gate's (`Conditions.agrees`), and
a callback that the world can enter is `G`'s entry at the function it
reaches (`Conditions.invites`). The closure of the guard under the moves
of `CCfg.Move`, which re-picks the source's step inside it, is the next
stage's (`CCfg.Guard.step`); this module defines the guard and its laws:
`CCfg.Guard.eq` (equal configurations in one module), `CCfg.Guard.mono`
(a stronger gate and guard), the entry law that `Conditions` feeds, and
`Conditions.guard_wait`, which reads a guarded waiting pair through
`Conditions.agrees` as a boundary guard.
-/

namespace Koan.CallInteraction

open Memory

variable {d : Dialect} [TyDenote d.Ty] [DialectSignature d] [TyRefinement d.Ty]
  {N : Type} [DecidableEq N] {w : N → Nat}

/-- A guard on pairs of configurations of a run with callbacks: a set of
pairs, the source's configuration first. A pair of frames runs the same ops
of the same function from an environment and a traced state that the
target's refine, and the frames are paired by the guard `G`. A pair of
waiting declarations is the same suspended call of the same declaration,
with an environment that the target's refines, at phases that `gate`
relates. Nothing else is guarded.

Each clause of `Koan.CallbackWorld.Conditions` supplies one part of the
guard at a call: the frame guard `G` at `select` and `tailSelect`'s
`EntryFor`, and the gate at a declaration's request and at each phase of
its exchange. -/
inductive CCfg.Guard (G : Guarded d N w) (gate : Koan.CallbackWorld.PhasesAt d N w) :
    CCfg d N w → CCfg d N w → Prop
  | run {f env os s f' env' os' s'}
      (matched : TCfg.Matched ⟨f, env, os, s⟩ ⟨f', env', os', s'⟩)
      (guarded : G ⟨f, env, os, s⟩ ⟨f', env', os', s'⟩) :
      CCfg.Guard G gate (.run f env os s) (.run f' env' os' s')
  | wait {f env o os name ts phase s f' env' o' os' name' ts' phase' s'}
      (frame : f = f') (environment : env.IsRefinedBy env') (op : o = o')
      (rest : os = os') (declared : name = name') (types : ts = ts')
      (gateAt : gate name ts (returnTypes o.op) phase s phase' s') :
      CCfg.Guard G gate (.wait f env o os name ts phase s)
        (.wait f' env' o' os' name' ts' phase' s')

/-- The matched pairs of configurations: the guard under the universal frame
relation. A pair of frames is matched when it runs the same ops of the same
function from an environment and a traced state that the target's refine; a
pair of waiting declarations is matched when it is the same suspended call
at phases that `gate` relates. -/
abbrev CCfg.Matched (gate : Koan.CallbackWorld.PhasesAt d N w) (c c' : CCfg d N w) : Prop :=
  CCfg.Guard (fun (_ _ : TCfg d N w) => True) gate c c'

/-- A stronger gate and a stronger frame guard guard everything the weaker
pair guards. -/
theorem CCfg.Guard.mono {G G' : Guarded d N w} {gate gate' : Koan.CallbackWorld.PhasesAt d N w}
    (hG : ∀ {c c' : TCfg d N w}, G c c' → G' c c')
    (hgate : ∀ name ts rs (p : CallBoundary d) s q t, gate name ts rs p s q t →
      gate' name ts rs p s q t) :
    ∀ {c c' : CCfg d N w}, CCfg.Guard G gate c c' → CCfg.Guard G' gate' c c'
  | _, _, .run matched guarded => .run matched (hG guarded)
  | _, _, .wait frame environment op rest declared types gateAt =>
    .wait frame environment op rest declared types (hgate _ _ _ _ _ _ _ gateAt)

/-- A guarded pair is matched: dropping `G` leaves a pair of the guard under
the universal frame relation. -/
theorem CCfg.Guard.matched {G : Guarded d N w} {gate : Koan.CallbackWorld.PhasesAt d N w}
    {c c' : CCfg d N w} (h : CCfg.Guard G gate c c') : CCfg.Matched gate c c' :=
  CCfg.Guard.mono (fun _ => trivial) (fun _ _ _ _ _ _ _ hgate => hgate) h

/-- A frame pair of the guard is matched. -/
theorem CCfg.Guard.run_matched {G : Guarded d N w} {gate : Koan.CallbackWorld.PhasesAt d N w}
    {f env os s f' env' os' s'}
    (h : CCfg.Guard G gate (.run f env os s) (.run f' env' os' s')) :
    TCfg.Matched ⟨f, env, os, s⟩ ⟨f', env', os', s'⟩ := by
  cases h with
  | run matched _ => exact matched

/-- A frame pair of the guard is in `G`. -/
theorem CCfg.Guard.run_guarded {G : Guarded d N w} {gate : Koan.CallbackWorld.PhasesAt d N w}
    {f env os s f' env' os' s'}
    (h : CCfg.Guard G gate (.run f env os s) (.run f' env' os' s')) :
    G ⟨f, env, os, s⟩ ⟨f', env', os', s'⟩ := by
  cases h with
  | run _ guarded => exact guarded

/-- A waiting pair of the guard is at the gate of its declaration. -/
theorem CCfg.Guard.wait_gate {G : Guarded d N w} {gate : Koan.CallbackWorld.PhasesAt d N w}
    {f env o os name ts phase s f' env' o' os' name' ts' phase' s'}
    (h : CCfg.Guard G gate (.wait f env o os name ts phase s)
      (.wait f' env' o' os' name' ts' phase' s')) :
    gate name ts (returnTypes o.op) phase s phase' s' := by
  cases h with
  | wait _ _ _ _ _ _ gateAt => exact gateAt

/-- In one module, the pairs of equal configurations are guarded, under the
equality relation, a gate that every phase has with itself, and reflexive
refinement of values: the source takes the target's own configuration. -/
theorem CCfg.Guard.eq {gate : Koan.CallbackWorld.PhasesAt d N w}
    (hrefl : ∀ {ty : d.Ty} (v : ⟦ty⟧), TyRefinement.IsRefinedBy v v)
    (hgate : ∀ name ts rs (phase : CallBoundary d) s, gate name ts rs phase s phase s)
    (c : CCfg d N w) :
    CCfg.Guard (fun (c c' : TCfg d N w) => c = c') gate c c := by
  cases c with
  | run f env os s =>
    exact .run ⟨rfl, rfl, Env.isRefinedBy_refl hrefl _, TraceState.isRefinedBy_refl _⟩ rfl
  | wait f env o os name ts phase s =>
    exact .wait rfl (Env.isRefinedBy_refl hrefl _) rfl rfl rfl rfl
      (hgate name ts (returnTypes o.op) phase s)

/-- Every matched pair is guarded by the universal frame relation. -/
theorem CCfg.Guard.of_matched {gate : Koan.CallbackWorld.PhasesAt d N w} {c c' : CCfg d N w}
    (h : CCfg.Matched gate c c') : CCfg.Guard (fun (_ _ : TCfg d N w) => True) gate c c' :=
  h

section Entry

variable [DecidableEq d.Ty] {lay : N → MemLayout}

/-- An entry of a function on values and traced states that refine others,
under the entry condition `Entry` that `Conditions` supplies for an
unchanged function, starts a guarded pair of frames. -/
theorem CCfg.Guard.entry {G : Guarded d N (unitsOf lay)}
    {gate : Koan.CallbackWorld.PhasesAt d N (unitsOf lay)}
    {g : Func d} {vs vs' : List (DVal d)} {s t : TraceState N (unitsOf lay)}
    (guarded : Entry G g vs s vs' t) (hvs : vs ⊑ vs') (hs : s ⊑ t)
    {body : List (Operation d)} {env env' : Env d}
    (h : g.enter vs = .ok (body, env)) (h' : g.enter vs' = .ok (body, env')) :
    CCfg.Guard G gate (.run g env body { s with mem := s.mem.enter })
      (.run g env' body { t with mem := t.mem.enter }) := by
  obtain ⟨env₀, h₀, henv⟩ := Func.enter_isRefinedBy hvs h'
  rw [h] at h₀
  cases h₀
  exact .run ⟨rfl, rfl, henv, TraceState.IsRefinedBy.enter hs⟩ (guarded body env env' h h')

/-- The entry condition of `select`, `tailSelect` and `invites` starts a
guarded pair of frames when the source's function is the unchanged one. -/
theorem CCfg.Guard.entryFor {G : Guarded d N (unitsOf lay)}
    {atCall : Koan.CallbackWorld.ReplacedAt d N (unitsOf lay)}
    {rename : Func d → Func d} {gate : Koan.CallbackWorld.PhasesAt d N (unitsOf lay)}
    {g : Func d} {vs vs' : List (DVal d)} {s t : TraceState N (unitsOf lay)}
    (entry : Koan.CallbackWorld.EntryFor lay G atCall rename g vs s vs' t)
    (same : g = rename g) (hvs : vs ⊑ vs') (hs : s ⊑ t)
    {body : List (Operation d)} {env env' : Env d}
    (h : g.enter vs = .ok (body, env)) (h' : g.enter vs' = .ok (body, env')) :
    CCfg.Guard G gate (.run g env body { s with mem := s.mem.enter })
      (.run g env' body { t with mem := t.mem.enter }) :=
  CCfg.Guard.entry (entry.1 same) hvs hs h h'

/-- A tail call's entry, at the states with the caller's frame left, starts a
guarded pair of frames too. -/
theorem CCfg.Guard.tailEntry {G : Guarded d N (unitsOf lay)}
    {gate : Koan.CallbackWorld.PhasesAt d N (unitsOf lay)}
    {g : Func d} {vs vs' : List (DVal d)} {s t : TraceState N (unitsOf lay)}
    (guarded : Entry G g vs { s with mem := s.mem.exit } vs' { t with mem := t.mem.exit })
    (hvs : vs ⊑ vs') (hs : s ⊑ t)
    {body : List (Operation d)} {env env' : Env d}
    (h : g.enter vs = .ok (body, env)) (h' : g.enter vs' = .ok (body, env')) :
    CCfg.Guard G gate (.run g env body { s with mem := s.mem.exit.enter })
      (.run g env' body { t with mem := t.mem.exit.enter }) := by
  obtain ⟨env₀, h₀, henv⟩ := Func.enter_isRefinedBy hvs h'
  rw [h] at h₀
  cases h₀
  exact .run ⟨rfl, rfl, henv, TraceState.IsRefinedBy.enter (TraceState.IsRefinedBy.exit hs)⟩
    (guarded body env env' h h')

/-- The tail call's entry condition of `tailSelect`, at the states with the
caller's frame left, starts a guarded pair of frames too. -/
theorem CCfg.Guard.tailEntryFor {G : Guarded d N (unitsOf lay)}
    {atCall : Koan.CallbackWorld.ReplacedAt d N (unitsOf lay)}
    {rename : Func d → Func d} {gate : Koan.CallbackWorld.PhasesAt d N (unitsOf lay)}
    {g : Func d} {vs vs' : List (DVal d)} {s t : TraceState N (unitsOf lay)}
    (entry : Koan.CallbackWorld.EntryFor lay G atCall rename g vs
      { s with mem := s.mem.exit } vs' { t with mem := t.mem.exit })
    (same : g = rename g) (hvs : vs ⊑ vs') (hs : s ⊑ t)
    {body : List (Operation d)} {env env' : Env d}
    (h : g.enter vs = .ok (body, env)) (h' : g.enter vs' = .ok (body, env')) :
    CCfg.Guard G gate (.run g env body { s with mem := s.mem.exit.enter })
      (.run g env' body { t with mem := t.mem.exit.enter }) :=
  CCfg.Guard.tailEntry (entry.1 same) hvs hs h h'

end Entry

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

/-- At a guarded waiting pair, `Conditions.agrees` reads the gate as a
boundary guard: the two phases are related, the target's traced state
refines the source's, and the two calls let escape the same handles. -/
theorem Conditions.guard_wait
    (guards : Conditions lay names ρ items surface access G atCall gate src tgt rename)
    {f env o os name ts phase s f' env' o' os' name' ts' phase' s'}
    (h : CCfg.Guard G gate (.wait f env o os name ts phase s)
      (.wait f' env' o' os' name' ts' phase' s')) :
    boundaryGuard (d := d) lay names phase s phase' s' :=
  guards.agrees name ts (returnTypes o.op) phase s phase' s'
    (CCfg.Guard.wait_gate h)

end Koan.CallbackWorld
