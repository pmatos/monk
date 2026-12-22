import Koan.Execution.CallbackSites
import Koan.Execution.CallBodyAllowed

/-!
# Entering a function with callbacks

A dispatch to a function of the module enters it at its entry block's ops
and runs what `Func.callBody` says around them (`enter_iff`): each result
gets its slot, a frame is entered, the callee receives its arguments
through their places, its ops run with callbacks, and on a return the call
gives its results and leaves the frame. A dispatch runs out of fuel, or
hits UB in its callee's ops, exactly where the ops do after one of its
entries (`enter_exh_iff`, `enter_of_enters_ub`). With the default hooks an
entry is a frame entered with the callee's environment of `Func.enter`
(`enter_iff_default`).

An unchanged function's entry guard (`Entry`) pairs each of the source's
entries with each of the target's that it refines, as `Func.GuardedEntry`
does for traced calls. A guarded dispatch then allows the target's paths
when the callee's ops do from each guarded pair of entries
(`entry_allowed`), if the places of a call are monotone and its results'
places are so once the frame is left. A tail call's entry guard
(`TailEntry`) pairs its entries in the caller's place, and a guarded tail
call's callee there allows the target's when the callee's ops do from each
guarded pair (`tail_entry_allowed`).
-/

namespace Koan.CallInteraction

open Memory

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  {A N : Type} [DecidableEq N] {w : N → Nat}
  [DialectDenote d (TraceM (Step A) (TraceState N w))]
  (respond : Respond d (TraceM (Step A) (TraceState N w))) {src tgt : Module d}

/-- The paths of a dispatch to a function, that do not get stuck, are those
of a call of it, entered at its entry block's ops. -/
theorem enter_iff {mod : Module d} {n : Nat} {g : Func d} {vs : List (DVal d)}
    {s : TraceState N w} {out : CompletedEnd d (Step A) (TraceState N w)} (h : out.NotStuck) :
    (enter respond mod n g vs).run s out ↔ ∃ ops genv,
      g.enter vs = .ok (ops, genv) ∧ Func.CallPath (program respond mod n) g vs ops s out := by
  rw [enter, Func.callWith_traceRun h]
  constructor
  · rintro ⟨⟨ops, genv⟩, hen, hb⟩
    exact ⟨ops, genv, hen, Func.callBody_iff.1 hb⟩
  · rintro ⟨ops, genv, hen, hp⟩
    exact ⟨_, hen, Func.callBody_iff.2 hp⟩

/-- With the default hooks, the paths of a dispatch to a function, that do
not get stuck, are those of its ops from the traced state with a frame
entered, each leaving it. -/
theorem enter_iff_default [HooksDefault d (TraceM (Step A) (TraceState N w))] {mod : Module d}
    {n : Nat} {g : Func d} {vs : List (DVal d)} {s : TraceState N w}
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

/-- A dispatch to a function runs out of fuel exactly where the function's
ops do, after one of its entries, its frame left. -/
theorem enter_exh_iff {mod : Module d} {n : Nat} {g : Func d} {vs : List (DVal d)}
    {s s' : TraceState N w} {mt : List (Step A)} :
    (enter respond mod n g vs).run s (.ok (.ok .fuelExhausted, mt, s')) ↔
      ∃ ops genv t s₁ env mt₁ s₂, g.enter vs = .ok (ops, genv) ∧
        Func.TEnters (Step A) g vs s t s₁ env ∧
        (program respond mod n g env ops).run s₁ (.ok (.ok .fuelExhausted, mt₁, s₂)) ∧
        mt = t ++ mt₁ ∧ s' = { s₂ with mem := s₂.mem.exit } := by
  rw [enter, Func.callWith_traceRun (TraceEnd.notStuck_ok _ _ _)]
  constructor
  · rintro ⟨⟨ops, genv⟩, hen, hb⟩
    obtain ⟨t, s₁, env, mt₁, s₂, hE, hr, rfl, rfl⟩ := Func.callBody_exh_iff.1 hb
    exact ⟨ops, genv, t, s₁, env, mt₁, s₂, hen, hE, hr, rfl, rfl⟩
  · rintro ⟨ops, genv, t, s₁, env, mt₁, s₂, hen, hE, hr, rfl, rfl⟩
    exact ⟨_, hen, Func.callBody_exh_iff.2 ⟨t, s₁, env, mt₁, s₂, hE, hr, rfl, rfl⟩⟩

/-- UB of a function's ops, after one of its call's entries, is UB of a
dispatch to it. -/
theorem enter_of_enters_ub {mod : Module d} {n : Nat} {g : Func d} {vs : List (DVal d)}
    {ops : List (Operation d)} {genv : Env d} (hen : g.enter vs = .ok (ops, genv))
    {s s₁ : TraceState N w} {t : List (Step A)} {env : Env d} (hE : Func.TEnters (Step A) g vs s t s₁ env)
    {r : String} {mt : List (Step A)} (h : (program respond mod n g env ops).run s₁ (.error (r, mt))) :
    (enter respond mod n g vs).run s (.error (r, t ++ mt)) := by
  rw [enter, Func.callWith_traceRun (TraceEnd.notStuck_error _ _)]
  exact ⟨_, hen, Func.callBody_of_enters_ub hE h⟩

variable [HRefinement A A] [TyRefinement d.Ty]

variable (A) in
/-- Guard unchanged function entries: each of the source's entries into the
function, after what the call does at the places of its signature (#53),
is paired in `G` with each of the target's that it refines. A replaced
function has its own local body-refinement contract. -/
def Entry (G : Guarded d N w) (g : Func d) (vs : List (DVal d)) (s : TraceState N w)
    (vs' : List (DVal d)) (t : TraceState N w) : Prop :=
  ∀ ops genv' t₁ s₁ env₁ t₁' s₁' env₁', g.enter vs' = .ok (ops, genv') →
    Func.TEnters (Step A) g vs s t₁ s₁ env₁ → Func.TEnters (Step A) g vs' t t₁' s₁' env₁' →
    env₁.IsRefinedBy env₁' → s₁ ⊑ s₁' → G ⟨g, env₁, ops, s₁⟩ ⟨g, env₁', ops, s₁'⟩

/-- A guarded dispatch allows each path of the target's, when the places of
a call are monotone and the callee's ops in the source allow the target's
from each guarded pair of entries, with traced states compared as they are
or, with the default hooks, once the frame is left. -/
theorem entry_allowed (hm : HooksTraceMonotone (Step A) (TraceState N w) d)
    {G : Guarded d N w} {g : Func d} {vs vs' : List (DVal d)} {s t : TraceState N w}
    (values : vs ⊑ vs') (states : s ⊑ t) (guarded : Entry A G g vs s vs' t) {n : Nat}
    (body : ∀ ops genv' t₁ s₁ env₁ t₁' s₁' env₁', g.enter vs' = .ok (ops, genv') →
      Func.TEnters (Step A) g vs s t₁ s₁ env₁ → Func.TEnters (Step A) g vs' t t₁' s₁' env₁' →
      env₁.IsRefinedBy env₁' → s₁ ⊑ s₁' → G ⟨g, env₁, ops, s₁⟩ ⟨g, env₁', ops, s₁'⟩ →
      ∀ e, (program respond tgt n g env₁' ops).run s₁' e →
        TAllowedExit (HooksDefault d (TraceM (Step A) (TraceState N w))) (fun k => (program respond src k g env₁ ops).run s₁) e)
    {out : CompletedEnd d (Step A) (TraceState N w)} (path : (enter respond tgt n g vs').run t out) :
    TAllowed (fun k => (enter respond src k g vs).run s) out := by
  by_cases completed : out.Done
  case neg => rcases out with ⟨_,_⟩ | ⟨(_ | (⟨_,_⟩ | _)),_,_⟩ <;> first | trivial | exact (completed trivial).elim
  obtain ⟨⟨ops, genv'⟩, hen', raw⟩ := (Func.callWith_traceRun completed.notStuck).1 path
  obtain ⟨genv, hen, -⟩ := Func.enter_isRefinedBy values hen'
  refine TAllowed.mono (c := fun k => (Func.callBody (program respond src k) g vs ops).run s)
    (fun k x done hx => (Func.callWith_traceRun done.notStuck).2 ⟨_, hen, hx⟩) ?_
  exact Func.callBody_tAllowed hm values states
    (fun t₁ s₁ env₁ t₁' s₁' env₁' hE hE' henv hs e he =>
      body ops genv' t₁ s₁ env₁ t₁' s₁' env₁' hen' hE hE' henv hs
        (guarded ops genv' t₁ s₁ env₁ t₁' s₁' env₁' hen' hE hE' henv hs) e he) raw

variable (A) in
/-- Guard an unchanged function's tail entries: each of the source's entries
into the function in its caller's place, after what the call does at the
places of its signature (#53), is paired in `G` with each of the target's
that it refines. -/
def TailEntry (G : Guarded d N w) (g : Func d) (vs : List (DVal d)) (s : TraceState N w)
    (vs' : List (DVal d)) (t : TraceState N w) : Prop :=
  ∀ ops genv' t₁ s₁ env₁ t₁' s₁' env₁', g.enter vs' = .ok (ops, genv') →
    Func.TTailEnters (Step A) g vs s t₁ s₁ env₁ → Func.TTailEnters (Step A) g vs' t t₁' s₁' env₁' →
    env₁.IsRefinedBy env₁' → s₁ ⊑ s₁' → G ⟨g, env₁, ops, s₁⟩ ⟨g, env₁', ops, s₁'⟩

/-- A guarded tail call's callee in its caller's place allows each path of
the target's once the innermost frame is left, when the places of a call
are monotone and the callee's ops in the source allow the target's from
each guarded pair of tail entries. -/
theorem tail_entry_allowed (hm : HooksTraceMonotone (Step A) (TraceState N w) d)
    {M M' : Module d} {G : Guarded d N w} {g : Func d} {vs vs' : List (DVal d)}
    {s t : TraceState N w} (values : vs ⊑ vs') (states : s ⊑ t) (guarded : TailEntry A G g vs s vs' t)
    {n : Nat}
    (body : ∀ ops genv' t₁ s₁ env₁ t₁' s₁' env₁', g.enter vs' = .ok (ops, genv') →
      Func.TTailEnters (Step A) g vs s t₁ s₁ env₁ → Func.TTailEnters (Step A) g vs' t t₁' s₁' env₁' →
      env₁.IsRefinedBy env₁' → s₁ ⊑ s₁' → G ⟨g, env₁, ops, s₁⟩ ⟨g, env₁', ops, s₁'⟩ →
      ∀ e, (program respond M' n g env₁' ops).run s₁' e →
        TAllowedExit (HooksDefault d (TraceM (Step A) (TraceState N w))) (fun k => (program respond M k g env₁ ops).run s₁) e)
    {out : CompletedEnd d (Step A) (TraceState N w)} (path : tailRun respond M' g vs' t n out) :
    TAllowedExit (HooksDefault d (TraceM (Step A) (TraceState N w))) (tailRun respond M g vs s) out := by
  obtain ⟨ops, genv', hen', raw⟩ := path
  obtain ⟨genv, hen, -⟩ := Func.enter_isRefinedBy values hen'
  refine TAllowedExit.mono (c := fun k => (Func.tailBody (program respond M k) g vs ops).run s)
    (fun k x _ hx => ⟨_, _, hen, hx⟩) ?_
  exact Func.tailBody_tAllowed hm values states
    (fun t₁ s₁ env₁ t₁' s₁' env₁' hE hE' henv hs e he =>
      body ops genv' t₁ s₁ env₁ t₁' s₁' env₁' hen' hE hE' henv hs
        (guarded ops genv' t₁ s₁ env₁ t₁' s₁' env₁' hen' hE hE' henv hs) e he) raw

end Koan.CallInteraction
