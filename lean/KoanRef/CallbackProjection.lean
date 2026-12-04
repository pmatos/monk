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

/-- Every actual path admits a public observation which expands to exactly
its execution prefix, including paths stopped inside a nested callback. -/
theorem drive_recorded (M : Module d) (handler : Response d (Phase E A R T) N W unit) (sh : RecordsPhase handler)
    (control : Control d N ε unit) (world : WorldCursor (Phase E A R T) N W) (saved : List (Suspended d × Nat)) :
    Recorded (control.depth saved.length) world.revActs → ∀ result,
      (drive M handler control world saved).toSet (.ok result) → ∃ n, Recorded n result.2.revActs := by
  fun_induction drive M handler control world saved with
  | case1 => rename_i ih; exact ih
  | case2 => rename_i ih; intro h result path; obtain ⟨b,hb⟩ := path; exact ih b h result hb
  | case3 | case5 | case6 | case7 | case9 | case10 =>
    intro h result path; cases path; exact ⟨_,h⟩
  | case4 => intro _ _ path; cases path
  | case8 => rename_i ih; exact ih
  | case11 world saved outer phase fuel mem word words hw act after cur msg hs
  | case12 world saved outer phase fuel mem word words hw act after cur _ _ _ hs
  | case14 world saved outer phase fuel mem word words hw act after cur _ _ _ _ hs =>
    intro h result path; cases path
    have shape := sh _ _ _ _ _ _ _ _ hs
    exact ⟨_, Recorded.next (n := saved.length) act (shape.1.symm ▸ h)⟩
  | case13 world saved outer phase fuel mem word words hw act after cur _ _ _ hs ih
  | case15 world saved outer phase fuel mem word words hw act after cur _ _ _ _ _ hs ih =>
    intro h result path
    have shape := sh _ _ _ _ _ _ _ _ hs
    change Recorded (saved.length + phase.depth) world.revActs at h
    have hn := Recorded.next (n := saved.length) act (shape.1.symm ▸ h)
    rw [shape.2] at hn
    exact ih hn result path

/-- Both kinds of UB carry their cursor: a dialect operation and a world
promise violation. The raw choice tree therefore has no untracked UB. -/
theorem drive_tracksUB (M : Module d) (handler : Response d A N W unit) (c : Control d N ε unit)
    (world : WorldCursor A N W) (saved : List (Suspended d × Nat)) (reason : String) :
    ¬ (drive M handler c world saved).toSet (.ub reason) := by
  fun_induction drive M handler c world saved with
  | case2 => rename_i ih; rintro ⟨b,hb⟩; exact ih b hb
  | case1 | case8 | case13 | case15 => assumption
  | _ => intro h; cases h

/-- Function entry with an empty trace produces a projectable prefix on
every path that reaches a reported end, including a fault or exhaustion. -/
theorem entry_projects (M : Module d) (handler : Response d (Phase E A R T) N W unit) (sh : RecordsPhase handler)
    (f : Func d) (args : HVector toType (f.params.map (·.2))) (fuel : Nat)
    (initial : TraceState N unit) (words : List W) (out : ScriptFinish d (Phase E A R T) N W unit)
    (h : (entry (ε := ε) M handler f args fuel ⟨initial, words, []⟩).toSet (.ok out)) :
    ∃ tr, project out.2.revActs.reverse = some tr ∧ tr.flatMap Observation.phases = out.2.revActs.reverse := by
  unfold entry at h
  split at h
  · cases h; exact Recorded.empty.project
  · rename_i ops env he
    obtain ⟨_,valid⟩ := drive_recorded (ε := ε) M handler sh (.program (.ops fuel f (Bindings.ofEnv env) ops initial.mem.enter) [])
      ⟨initial.escaped,words,[]⟩ [] Recorded.empty _ h
    exact valid.project

theorem entry_tracksUB (M : Module d) (handler : Response d A N W unit) (f : Func d)
    (args : HVector toType (f.params.map (·.2))) (fuel : Nat) (s : ScriptState A N W unit) (reason : String) :
    ¬ (entry (ε := ε) M handler f args fuel s).toSet (.ub reason) := by
  unfold entry
  split
  · intro h; cases h
  · exact drive_tracksUB M handler _ _ _ reason

end KoanRef.Machine.Callback
