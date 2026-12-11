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
  ∀ fr params phase word s next act after, handler fr params phase word s = .ok (next,act,after) →
    depthChange act.event = phase.depth ∧ depthChange act.answer = CallbackWorld.transferDepth next

/-- A selected operation records only ordinary phases at the current depth. -/
def RecordsOps (ops : OpHandler d (Phase E A R T) N W unit) : Prop :=
  ∀ n op h args s, Recorded n s.revActs → Recorded n (ops.respond op h args s).2.revActs

/-- Every actual path admits a public observation which expands to exactly
its execution prefix, including paths stopped inside a nested callback. -/
theorem drive_recorded (M : Module d) (handler : Response d (Phase E A R T) N W unit) (sh : RecordsPhase handler)
    (ops : OpHandler d (Phase E A R T) N W unit) (so : RecordsOps ops)
    (control : Control d N ε unit) (world : WorldCursor (Phase E A R T) N W) (saved : List (Suspended d × Nat)) :
    Recorded (control.depth saved.length) world.revActs → ∀ result,
      (drive M handler control world saved ops).toSet (.ok result) → ∃ n, Recorded n result.2.revActs := by
  fun_induction drive M handler control world saved ops with
  | case1 => rename_i ih; exact ih
  | case2 => rename_i ih; intro h result path; obtain ⟨b,hb⟩ := path; exact ih b h result hb
  | case3 | case5 | case6 | case7 | case11 | case12 =>
    intro h result path; cases path; exact ⟨_,h⟩
  | case4 => intro _ _ path; cases path
  | case8 => rename_i ih; exact ih
  | case9 =>
    rename_i world saved c st n f env o os args mem stack selected hp e s hres
    intro h result path; cases path
    have hs := so _ o.op selected args (world.atMem mem) h
    rw [hres] at hs
    exact ⟨_, hs⟩
  | case10 =>
    rename_i world saved c st n f env o os args mem stack selected hp vs s hres ih
    intro h
    have hs := so _ o.op selected args (world.atMem mem) h
    rw [hres] at hs
    exact ih hs
  | case13 world saved outer phase fuel mem word words hw act after cur msg hs
  | case14 world saved outer phase fuel mem word words hw act after cur _ _ _ hs
  | case16 world saved outer phase fuel mem word words hw act after cur _ _ _ _ hs =>
    intro h result path; cases path
    have shape := sh _ _ _ _ _ _ _ _ hs
    exact ⟨_, Recorded.next (n := saved.length) act (shape.1.symm ▸ h)⟩
  | case15 world saved outer phase fuel mem word words hw act after cur _ _ _ hs ih
  | case17 world saved outer phase fuel mem word words hw act after cur _ _ _ _ _ hs ih =>
    intro h result path
    have shape := sh _ _ _ _ _ _ _ _ hs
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
  | case2 => rename_i ih; rintro ⟨b,hb⟩; exact ih b hb
  | case1 | case8 | case10 | case15 | case17 => assumption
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
