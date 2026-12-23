import KoanRef.CallbackMachine
import Koan.Execution.CallbackNesting

namespace KoanRef.Machine.Callback

open Koan Memory CallbackTrace

variable {d : Dialect} [TyDenote d.Ty] [DialectSignature d] [DecidableEq d.Ty] [DialectCall d]
  {E A R T N W ε : Type} [DecidableEq N] {unit : N → Nat}
  [md : DialectDenote d (StateT (Memories N unit) (ChoiceTree ε))]

/-- The expected nesting of the public projection at a machine position.
A returned callback has left its ordinary frame, but its request still
awaits a continuation from the world. -/
def Control.depth (saved : Nat) : Control d N ε unit → Nat
  | .program .. => saved
  | .respond _ boundary .. => saved + boundary.depth

/-- A handler identifies each new or resumed invocation with its current
state, and every request with the transfer to that callback. -/
def RecordsPhase (handler : Response d (Phase E A R T) N W unit) : Prop :=
  ∀ fr params results phase word s next act after, handler fr params results phase word s = .ok (next,act,after) →
    depthChange act.event = phase.depth ∧ depthChange act.answer = CallbackWorld.transferDepth next

/-- A selected operation records only ordinary phases at the current depth. -/
def RecordsOps (ops : OpHandler d (Phase E A R T) N W unit) : Prop :=
  ∀ n op h args s, Recorded n s.revActs → Recorded n (ops.respond op h args s).2.revActs

omit [DialectSignature d] [DecidableEq d.Ty] [DialectCall d] [DecidableEq N] md in
/-- A path of `quietAt` ends at a leaf of its tree, with the cursor
`world`, or is a path of its continuation. -/
theorem quietAt_paths {α : Type} {P : ScriptFinish d A N W unit → Prop} (world : WorldCursor A N W)
    (t : ChoiceTree ε (α × Memories N unit)) (k : α → ScriptState A N W unit → ScriptTree d A N W ε unit)
    (hw : ∀ r, P (.error (.ub r), world))
    (hk : ∀ a mem result, (k a (world.atMem mem)).toSet (.ok result) → P result) :
    ∀ result, (quietAt world t k).toSet (.ok result) → P result := by
  induction t with
  | pure p => exact hk p.1 p.2
  | ub r => intro result h; cases h; exact hw r
  | noOutcome => intro _ h; cases h
  | choose w kd next ih => rintro result ⟨b, hb⟩; exact ih b result hb

omit [DialectSignature d] [DecidableEq d.Ty] [DialectCall d] [DecidableEq N] md in
/-- An UB path of `quietAt` is one of its continuation: the tree's own UB
becomes a path that carries its cursor. -/
theorem quietAt_ub {α : Type} (world : WorldCursor A N W)
    (t : ChoiceTree ε (α × Memories N unit)) (k : α → ScriptState A N W unit → ScriptTree d A N W ε unit)
    (reason : String) (hk : ∀ a mem, ¬ (k a (world.atMem mem)).toSet (.ub reason)) :
    ¬ (quietAt world t k).toSet (.ub reason) := by
  induction t with
  | pure p => exact hk p.1 p.2
  | ub r => intro h; cases h
  | noOutcome => intro h; cases h
  | choose w kd next ih => rintro ⟨b, hb⟩; exact ih b hb

/-- Every actual path admits a public observation which expands to exactly
its execution prefix, including paths stopped inside a nested callback. -/
theorem drive_recorded (M : Module d) (handler : Response d (Phase E A R T) N W unit) (sh : RecordsPhase handler)
    (ops : OpHandler d (Phase E A R T) N W unit) (so : RecordsOps ops)
    (control : Control d N ε unit) (world : WorldCursor (Phase E A R T) N W) (saved : List (Suspended d × Nat)) :
    Recorded (control.depth saved.length) world.revActs → ∀ result,
      (drive M handler control world saved ops).toSet (.ok result) → ∃ n, Recorded n result.2.revActs := by
  fun_induction drive M handler control world saved ops with
  | case1 => rename_i ih; exact ih
  | case2 =>
    rename_i world saved c st fr args mem stack hp e he ih
    intro h result path
    refine quietAt_paths (P := fun r => ∃ n, Recorded n r.2.revActs) world _ _ (fun _ => ⟨_, h⟩)
      (fun slots m r p => ?_) result path
    exact quietAt_paths (P := fun r => ∃ n, Recorded n r.2.revActs) world _ _ (fun _ => ⟨_, h⟩)
      (fun args' m' r' p' => ih slots args' _ h r' p') r p
  | case3 => rename_i ih; intro h result path; obtain ⟨b,hb⟩ := path; exact ih b h result hb
  | case4 | case6 | case7 | case8 | case12 | case13 =>
    intro h result path; cases path; exact ⟨_,h⟩
  | case5 => intro _ _ path; cases path
  | case9 => rename_i ih; exact ih
  | case10 =>
    rename_i world saved c st n f env o os args mem stack selected hp e s hres
    intro h result path; cases path
    have hs := so _ o.op selected args (world.atMem mem) h
    rw [hres] at hs
    exact ⟨_, hs⟩
  | case11 =>
    rename_i world saved c st n f env o os args mem stack selected hp vs s hres ih
    intro h
    have hs := so _ o.op selected args (world.atMem mem) h
    rw [hres] at hs
    exact ih hs
  | case14 world saved outer phase fuel mem word words hw act after cur msg hs
  | case15 world saved outer phase fuel mem word words hw act after cur _ _ _ _ hs
  | case18 world saved outer phase fuel mem word words hw act after cur _ _ _ _ _ hs
  | case19 world saved outer phase fuel mem word words hw act after cur _ _ _ _ hs =>
    intro h result path; cases path
    have shape := sh _ _ _ _ _ _ _ _ _ hs
    exact ⟨_, Recorded.next (n := saved.length) act (shape.1.symm ▸ h)⟩
  | case17 world saved outer phase fuel mem word words hw act after cur vs pads slots hf hty hs ih =>
    intro h result path
    have shape := sh _ _ _ _ _ _ _ _ _ hs
    change Recorded (saved.length + phase.depth) world.revActs at h
    have hn := Recorded.next (n := saved.length) act (shape.1.symm ▸ h)
    refine quietAt_paths (P := fun r => ∃ n, Recorded n r.2.revActs) cur _ _ (fun _ => ⟨_, hn⟩)
      (fun ws m r p => ?_) result path
    revert p
    cases outer.frame.resume ws with
    | error e => intro p; cases p; exact ⟨_, hn⟩
    | ok env =>
      intro p
      rw [shape.2] at hn
      exact ih _ env hn r p
  | case16 world saved outer phase fuel mem word words hw act after cur _ _ _ _ hs ih
  | case20 world saved outer phase fuel mem word words hw act after cur _ _ _ _ _ hs ih =>
    intro h result path
    have shape := sh _ _ _ _ _ _ _ _ _ hs
    change Recorded (saved.length + phase.depth) world.revActs at h
    have hn := Recorded.next (n := saved.length) act (shape.1.symm ▸ h)
    rw [shape.2] at hn
    exact ih hn result path

/-- Both kinds of UB carry their cursor: a dialect operation and a world
promise violation. The raw choice tree therefore has no untracked UB. -/
theorem drive_tracksUB (M : Module d) (handler : Response d A N W unit) (c : Control d N ε unit)
    (world : WorldCursor A N W) (saved : List (Suspended d × Nat)) (reason : String)
    (ops : OpHandler d A N W unit) :
    ¬ (drive M handler c world saved ops).toSet (.ub reason) := by
  fun_induction drive M handler c world saved ops with
  | case2 =>
    rename_i ih
    exact quietAt_ub _ _ _ reason fun slots _ => quietAt_ub _ _ _ reason fun args' _ => ih slots args' _
  | case3 => rename_i ih; rintro ⟨b,hb⟩; exact ih b hb
  | case17 =>
    rename_i outer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih
    refine quietAt_ub _ _ _ reason fun ws _ => ?_
    cases outer.frame.resume ws with
    | error e => intro h; cases h
    | ok env => exact ih _ env
  | case1 | case9 | case11 | case16 | case20 => assumption
  | _ => intro h; cases h

/-- Function entry with an empty trace produces a projectable prefix on
every path that reaches a reported end, including a fault or exhaustion. -/
theorem entry_projects (M : Module d) (handler : Response d (Phase E A R T) N W unit) (sh : RecordsPhase handler)
    (ops : OpHandler d (Phase E A R T) N W unit) (so : RecordsOps ops)
    (f : Func d) (args : HVector toType (f.params.map (·.2))) (fuel : Nat)
    (initial : TraceState N unit) (words : List W) (out : ScriptFinish d (Phase E A R T) N W unit)
    (h : (entry (ε := ε) M handler f args fuel ⟨initial, words, []⟩ ops).toSet (.ok out)) :
    ∃ tr, project out.2.revActs.reverse = some tr ∧ tr.flatMap Observation.phases = out.2.revActs.reverse := by
  unfold entry at h
  split at h
  · cases h; exact Recorded.empty.project
  · rename_i body env he
    obtain ⟨_,valid⟩ := drive_recorded (ε := ε) M handler sh ops so (.program (.slot none fuel f body args.toDVals
      ((resultSlots (m := StateT (Memories N unit) (ChoiceTree ε)) f.resultAttrsAll f.results).run initial.mem)) [])
      ⟨initial.escaped,words,[]⟩ [] Recorded.empty _ h
    exact valid.project

theorem entry_tracksUB (M : Module d) (handler : Response d A N W unit) (f : Func d)
    (args : HVector toType (f.params.map (·.2))) (fuel : Nat) (s : ScriptState A N W unit) (reason : String)
    (ops : OpHandler d A N W unit) :
    ¬ (entry (ε := ε) M handler f args fuel s ops).toSet (.ub reason) := by
  unfold entry
  split
  · intro h; cases h
  · exact drive_tracksUB M handler _ _ _ reason ops

end KoanRef.Machine.Callback
