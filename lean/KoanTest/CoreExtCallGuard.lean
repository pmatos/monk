import KoanTest.CoreExtCallRule

/-!
The cut of #51 at an actual fixed declaration call. The guard must select
the direct call's operands and state. Thus comparison fails on Q4's
poison pointer, on a caller resuming with that pointer after a replacement
(Q5), and on reversed handles (Q6). It succeeds with a shared pointer and
a refined non-pointer argument, and on identical configurations after a
source choice.
-/

namespace KoanTest.CoreExtCallGuard

open Koan Koan.Core Koan.Memory KoanTest.CoreExtCallRule

private abbrev A := DialectTrace.Acts CoreDialect
private abbrev S := TraceState Nat w
private abbrev lay : Nat → MemLayout := fun _ => MemLayout.default
local instance : DialectRun CoreDialect (TraceM (Step A) S) :=
  DialectTrace.stepAt (d := CoreDialect) lay id RunItems.empty

private abbrev types : List Ty := [.ptr 0, .int 32]
private abbrev Args := HVector (toType (Ty := Core.Ty)) types
private def ext := op [] (.call "g" types []) ["p", "n"]
private def ret := op [] (.ret []) []
private def f : Func CoreDialect :=
  { name := "f", params := [("p", .ptr 0), ("n", .int 32)], results := [],
    body := { blocks := [{ label := "entry", params := [], body := [ext, ret] }] } }
private def M : Module CoreDialect :=
  { items := [.func f, .extern { name := "g", params := f.params, results := [] }], locs := [] }
private def env (a : Args) : Env CoreDialect := ["p", "n"].zip a.toDVals
private def cfg (a : Args) (s : S) : TCfg CoreDialect Nat w := ⟨f, env a, [ext, ret], s⟩
private abbrev agree := ExtAgree.escaped (d := CoreDialect) (w := w) id

private theorem operands (a : Args) : (env a).operands (sig ext.op) ext.operands = .ok a := by
  cases a with | cons p tail => cases tail with | cons n rest => cases rest; rfl

private theorem fixed_args {mod : Module CoreDialect} {args : Args} {s s₁ : S}
    {n n' : Nat} {sym : Name} {ts : List CoreDialect.Ty} {av : HVector toType ts} {tr : List (Step A)}
    (call : Func.TCallsAt mod ext args s n sym ts av n' tr s₁) :
    av.toDVals = args.toDVals ∧ s₁ = s ∧ sym = "g" := by
  cases call with
  | fixed h => exact ⟨rfl, rfl, by change some (Callee.fixed "g") = some (Callee.fixed sym) at h; cases h; rfl⟩
  | picked h => cases h

/-- At the caller's direct call, every guard must give us the very argument
vectors and states in the two environments. This also applies to the pair
selected by the caller's move after a black box returns. -/
private theorem guard_requires_agreement {M₀ : Module CoreDialect} {G : TCfg CoreDialect Nat w → _ → Prop}
    {atCall : Func CoreDialect → CallInputRel CoreDialect S}
    (guard : TCfg.Guard A agree M₀ M G atCall) {a b : Args} {s u : S}
    (initial : G (cfg a s) (cfg b u)) (ha : a.Forall₂ TyRefinement.IsRefinedBy b) (hs : s ⊑ u) :
    agree a.toDVals s b.toDVals u := by
  have ct : Func.TCallsAt M ext b u 0 "g" types b 0 ([] : List (Step A)) u := .fixed rfl
  have cs : Func.TCallsAt M₀ ext a s 0 "g" types a 0 ([] : List (Step A)) s := .fixed rfl
  obtain ⟨av, tr, s₁, call, _, _, _, ag⟩ := guard.ext initial rfl rfl (operands a) (operands b)
    rfl rfl ct rfl rfl ⟨a, [], s, cs, ha, trivial, hs⟩
  obtain ⟨argsEq, rfl, _⟩ := fixed_args call
  rwa [argsEq] at ag

private def ptr : ⟦(Ty.ptr 0)⟧ := .value ⟨some 0, 0⟩
private def poisonPtr : Args := .cons .poison (.cons (.value 5) .nil)
private def livePtr : Args := .cons ptr (.cons (.value 5) .nil)

/-- The input cut (Q4) and the caller's post-return cut (Q5) exclude the
same pair at the declaration, including when the old callee returned
poison and its replacement returned this pointer. -/
example {old : Module CoreDialect} {G : TCfg CoreDialect Nat w → _ → Prop}
    {atCall : Func CoreDialect → CallInputRel CoreDialect S}
    (hG : TCfg.Guard A agree old M G atCall) : ¬ G (cfg poisonPtr q4) (cfg livePtr q4) := by
  intro h
  have bad := guard_requires_agreement hG h ⟨trivial, rfl, trivial⟩ (TraceState.isRefinedBy_refl _)
  unfold agree ExtAgree.escaped TraceState.escapeCall at bad
  rw [TraceState.reach, dite_eq_right (by decide), TraceState.reach, dite_eq_left (by decide),
    TraceState.reach, dite_eq_right (by decide)] at bad
  cases bad

/-- Earlier escaped memory can give different handles even when the value
arguments agree. The two memories still refine, unit by unit. -/
example {G : TCfg CoreDialect Nat w → _ → Prop} (hG : TCfg.Guard A agree M M G) :
    ¬ G (cfg poisonPtr q6src) (cfg poisonPtr q6tgt) := by
  have hs : q6src ⊑ q6tgt := by
    refine ⟨Memories.IsRefinedBy.set (Memories.isRefinedBy_refl _) 0 ?_, rfl⟩
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨trivial, rfl, rfl, trivial⟩⟩,
      Block.isRefinedBy_refl _, Block.isRefinedBy_refl _, trivial⟩
  intro h
  have bad := guard_requires_agreement hG h (HVector.forall₂_refl (fun v => Ty.isRefinedBy_refl v) _) hs
  unfold agree ExtAgree.escaped TraceState.escapeCall at bad
  iterate 3 rw [TraceState.reach, dite_eq_left (by decide)] at bad
  rw [TraceState.reach, dite_eq_right (by decide)] at bad
  iterate 3 rw [TraceState.reach, dite_eq_left (by decide)] at bad
  rw [TraceState.reach, dite_eq_right (by decide)] at bad
  cases bad

/-- The Q4 source and target function entries cannot be guarded. Entering a
frame keeps this local allocation live, so it still receives a handle only on
the target's call. -/
example : ¬ f.GuardedEntry A agree M M poisonPtr.toDVals q4 livePtr.toDVals q4 := by
  rintro ⟨G, guard, enters⟩
  let u := { q4 with mem := q4.mem.enter }
  letI : HooksDefault CoreDialect (TraceM (Step A) S) :=
    TraceHooksDefault.stepAt (d := CoreDialect) lay id RunItems.empty
  have hr : poisonPtr.Forall₂ TyRefinement.IsRefinedBy livePtr := ⟨trivial, rfl, trivial⟩
  have initial : G (cfg poisonPtr u) (cfg livePtr u) := enters _ _ _ _ _ _ _ _ rfl
    (Func.TEnters.default (HooksDefault.at inferInstance _)) (Func.TEnters.default (HooksDefault.at inferInstance _))
    (Env.isRefinedBy_bindParams f (HVector.toDVals_isRefinedBy (d := CoreDialect) hr)) (TraceState.isRefinedBy_refl _)
  have bad := guard_requires_agreement guard initial ⟨trivial, rfl, trivial⟩ (TraceState.isRefinedBy_refl _)
  unfold agree ExtAgree.escaped TraceState.escapeCall at bad
  rw [TraceState.reach, dite_eq_right (by decide), TraceState.reach, dite_eq_left (by decide),
    TraceState.reach, dite_eq_right (by decide)] at bad
  cases bad

/-- Q7 order A: a direct pointer into allocation 2 takes the next handle
before the walk of an earlier escape that reaches 1 and 2. A guard comparing
those calls on ordered handles therefore excludes this pair. -/
example {G : TCfg CoreDialect Nat w → _ → Prop} (guard : TCfg.Guard A agree M M G) :
    let two : Args := .cons (.value ⟨some 2, 0⟩) (.cons (.value 5) .nil)
    ¬ G (cfg poisonPtr order) (cfg two order) := by
  intro two h
  have bad := guard_requires_agreement guard h ⟨trivial, rfl, trivial⟩ (TraceState.isRefinedBy_refl _)
  let src : S := { order with escaped := [(0, 0), (0, 1), (0, 2)] }
  let tgt : S := { order with escaped := [(0, 0), (0, 2), (0, 1)] }
  change (order.reach id 0).escaped =
    (({ order with escaped := [(0, 0), (0, 2)] } : S).reach id 0).escaped at bad
  conv at bad =>
    lhs
    rw [TraceState.reach, dite_eq_left (by decide)]
    change (src.reach id 1).escaped
    rw [TraceState.reach, dite_eq_left (by decide)]
    change (src.reach id 2).escaped
    rw [TraceState.reach, dite_eq_left (by decide)]
    change (src.reach id 3).escaped
    rw [TraceState.reach, dite_eq_right (by decide)]
  conv at bad =>
    rhs
    rw [TraceState.reach, dite_eq_left (by decide)]
    change (tgt.reach id 1).escaped
    rw [TraceState.reach, dite_eq_left (by decide)]
    change (tgt.reach id 2).escaped
    rw [TraceState.reach, dite_eq_left (by decide)]
    change (tgt.reach id 3).escaped
    rw [TraceState.reach, dite_eq_right (by decide)]
  cases bad

private theorem next_after_call {c d : TCfg CoreDialect Nat w} {t F}
    (h : TCfg.Next A M c d t F) (hos : c.os = [ext, ret]) : d.os = [ret] := by
  cases h <;> cases hos <;> first | rfl | contradiction

private theorem next_after_ret {c d : TCfg CoreDialect Nat w} {t F}
    (h : TCfg.Next A M c d t F) (hos : c.os = [ret]) : False := by
  cases h with
  | goto _ _ _ _ _ jump => cases hos; simp [ret, op, Func.jump, stuck] at jump
  | _ => cases hos; contradiction

/-- The immediate declaration and its return form a guard whenever the two
direct calls agree. Only the return is left after the world answers. -/
private theorem call_guard (a b : Args) (s u : S) (same : agree a.toDVals s b.toDVals u) :
    ∃ G, TCfg.Guard A agree M M G ∧ G (cfg a s) (cfg b u) := by
  let G := fun c d => (c = cfg a s ∧ d = cfg b u) ∨ (d.os = [ret])
  refine ⟨G, ?_, .inl ⟨rfl, rfl⟩⟩
  constructor
  · intros; trivial
  · intro c d d₁ t F hG step matched
    obtain ⟨c₁, t₁, F₁, move, hm, ht⟩ := matched
    refine ⟨_, _, _, move, hm, ht, .inr ?_⟩
    rcases hG with ⟨rfl, rfl⟩ | last
    · exact next_after_call step rfl
    · exact (next_after_ret step last).elim
  · intro c d o os av bv n n' sym ts ca tr s₁ g g' body genv hG hos hos' ha hb _ hterm ct _ target
    rcases hG with ⟨rfl, rfl⟩ | last
    · cases hos'
      rw [(fixed_args ct).2.2] at target
      cases target
    · rw [last] at hos'
      cases hos'
      cases hterm
  · intro c d o os av bv n n' sym ts ca tr s₁ g g' body genv hG hos hos' ha hb _ hterm ct
    rcases hG with ⟨rfl, rfl⟩ | last
    · cases hos'
      cases hterm
    · rw [last] at hos'
      cases hos'
      cases ct with
      | fixed h => cases h
      | picked h _ => cases h
  · intro c d o os av bv n n' sym ts ca tr s₁ hG hos hos' ha hb _ hterm ct _ _ source
    rcases hG with ⟨rfl, rfl⟩ | last
    · cases hos'
      rw [show (cfg a s).env = env a from rfl, operands] at ha
      rw [show (cfg b u).env = env b from rfl, operands] at hb
      cases ha
      cases hb
      obtain ⟨av, tr₀, s₀, cs, hr, ht, hs⟩ := source
      refine ⟨av, tr₀, s₀, cs, hr, ht, hs, ?_⟩
      obtain ⟨ae, rfl, _⟩ := fixed_args cs
      obtain ⟨be, rfl, _⟩ := fixed_args ct
      rwa [ae, be]
    · rw [last] at hos'
      cases hos'
      cases hterm

/-- A pointer and a poison integer in an actual declaration call: only the
pointer contributes a root. The callee sees the allocation at handle zero
on both inputs, whatever the integer. -/
example (s : S) : f.GuardedEntry A agree M M
    ((.cons ptr (.cons .poison .nil) : Args).toDVals) s livePtr.toDVals s := by
  let a : Args := .cons ptr (.cons .poison .nil)
  let u := { s with mem := s.mem.enter }
  obtain ⟨G, guard, start⟩ := call_guard a livePtr u u rfl
  refine ⟨G, guard, ?_⟩
  letI : HooksDefault CoreDialect (TraceM (Step A) S) :=
    TraceHooksDefault.stepAt (d := CoreDialect) lay id RunItems.empty
  intro body env₀ t s₁ env₁ t' s₁' env₁' h₀ hE hE' _ _
  obtain ⟨rfl, rfl, rfl⟩ := hE.eq_default (HooksDefault.at inferInstance _)
  obtain ⟨rfl, rfl, rfl⟩ := hE'.eq_default (HooksDefault.at inferInstance _)
  cases h₀
  exact start

/-- Calling the declaration and returning from the caller consumes two
steps. A world that gives no results and takes no actions sees precisely
the call from the newly escaped state. The proof goes through the
interpreter's declaration dispatch. -/
example (a : Args) (s : S) :
    let u := s.escapeCall id (HasPtrs.ptrs a.toDVals)
    let act : A := ⟨Event.ofCall id u "g" a.toDVals, ([], [])⟩
    Func.traceOps (Step A) M 2 f (env a) [ext, ret] s
      (.ok (.ok (.ret ([], 0)), [.tick, .act act, .tick], u)) := by
  let u := s.escapeCall id (HasPtrs.ptrs a.toDVals)
  let act : A := ⟨Event.ofCall id u "g" a.toDVals, ([], [])⟩
  have hc : traceExtCall id "g" a.toDVals [] s (.ok ([], [act], u)) :=
    (traceExtCall_iff _).2 ⟨[], [], u, [], rfl, rfl, rfl⟩
  have call : DialectExtCall.extCall (d := CoreDialect) (m := TraceM (Step A) S)
      "g" a.toDVals [] s (.ok ([], [.tick, .act act], u)) :=
    (TraceM.bind_apply _ _ _ _).2 (.inl ⟨(), [.tick], s, _, rfl, ⟨_, hc, rfl⟩, rfl⟩)
  have exit : DialectDenote.exit (d := CoreDialect) (m := TraceM (Step A) S) ret.op .nil u
      (.ok (.ret, [.tick], u)) :=
    (TraceM.bind_apply _ _ _ _).2 (.inl ⟨(), [.tick], u, _, rfl,
      ⟨_, .inl ⟨Exit.ret, u.mem, rfl, rfl⟩, rfl⟩, rfl⟩)
  have hr : Func.traceOps (Step A) M 1 f (env a) [ret] u (.ok (.ok (.ret ([], 0)), [.tick], u)) :=
    (Func.tStepPath_iff (TraceEnd.notStuck_ok _ _ _)).2
      (.ret (o := ret) (args := .nil) rfl rfl rfl rfl exit rfl rfl)
  exact (Func.tStepPath_iff (TraceEnd.notStuck_ok _ _ _)).2
    (.ext (M := M) (o := ext) (os := [ret]) (e := .ok (.ok (.ret ([], 0)), [.tick], u)) (args := a) (vs := []) rfl (operands a) rfl (.fixed rfl) rfl rfl call rfl rfl hr)

end KoanTest.CoreExtCallGuard
