import KoanRef.CallbackResponse

namespace KoanRef.Machine.Callback

open Koan Memory Bindings

variable {d : Dialect} [TyDenote d.Ty] [DialectSignature d] [DecidableEq d.Ty] [DialectCall d]
  {A N W ε : Type} [DecidableEq N] {unit : N → Nat}
  [md : DialectDenote d (StateT (Memories N unit) (ChoiceTree ε))]
  [sd : DialectDenote d (ScriptMonad A N W ε unit)]

/-- The state-and-choice action that consumes a word only after it decodes
and validates at the current call. A forbidden callback leaves its act
in the trace before reporting program UB. -/
def consume (handler : Response d A N W unit) (fr : Frame d) (params : List d.Ty)
    (boundary : CallBoundary d) (s : ScriptState A N W unit) :
    Except Script.Fault (CallResponse d) × ScriptState A N W unit :=
  match s.remaining with
  | [] => (.error (.misfit s!"there is no answer for the call to @{fr.s}"), s)
  | word :: words =>
    match handler fr params boundary word s.state with
    | .error msg => (.error (.misfit msg), s)
    | .ok (how, act, after) => (how.mapError Script.Fault.ub, ⟨after,words,act :: s.revActs⟩)

def Implements (M : Module d) (respond : Koan.Respond d (ScriptMonad A N W ε unit))
    (handler : Response d A N W unit) : Prop := ∀ fr params boundary s,
  (respond M fr.s params (returnTypes fr.o.op) boundary).run s = .pure (consume handler fr params boundary s)

/-- The mathematical continuation of a running program or a suspended
world invocation. Both carry the same ordinary and callback frames. -/
def meaning (M : Module d) (respond : Koan.Respond d (ScriptMonad A N W ε unit))
    (world : WorldCursor A N W) (saved : List (Suspended d × Nat)) : Control d N ε unit → ScriptTree d A N W ε unit :=
  letI := CallInteraction.ofResponses respond
  fun
  | .program c callers => controlSem M (suspendedKont M respond saved) world callers c
  | .respond outer boundary fuel mem => scriptAt (ask M respond outer fuel boundary >>= finish M outer.frame)
      (world.atMem mem) (kont M (suspendedKont M respond saved) outer.callers)

/-- The fast machine's whole tree is the reference semantics, even when
an external call holds multiple nested functions and pending responses. -/
theorem drive_eq (quiet : QuietRules (d := d) (A := A) (N := N) (W := W) (ε := ε) (unit := unit))
    (M : Module d) (respond : Koan.Respond d (ScriptMonad A N W ε unit))
    (handler : Response d A N W unit) (hr : Implements M respond handler)
    (c : Control d N ε unit) (world : WorldCursor A N W) (saved : List (Suspended d × Nat)) :
    drive M handler c world saved = meaning M respond world saved c := by
  letI := CallInteraction.ofResponses respond
  fun_induction drive M handler c world saved with
  | case1 => rename_i world saved c st fr args mem stack hp ih
             rw [ih, meaning, ← pause_eq respond quiet M _ (suspended_exhausts M respond saved), hp]; rfl
  | case2 => rename_i world saved c st w kd k hp ih
             rw [meaning, ← pause_eq respond quiet M _ (suspended_exhausts M respond saved), hp]
             exact congrArg (ChoiceTree.choose w kd) (funext ih)
  | case3 | case4 | case5 | case6 =>
    rename_i world saved c st hp
    rw [meaning, ← pause_eq respond quiet M _ (suspended_exhausts M respond _), hp]; rfl
  | case7 => rename_i hp
             rw [meaning, ← pause_eq respond quiet M _ (suspended_exhausts M respond []), hp]; rfl
  | case8 => rename_i hp ih
             rw [ih, meaning, ← pause_eq respond quiet M _ (suspended_exhausts M respond _), hp]; rfl
  | case9 world saved outer boundary fuel mem hw =>
    rw [meaning, ask_at, scriptAt_lift, hr outer.frame outer.params boundary (world.atMem mem)]
    simp only [consume, WorldCursor.atMem, hw, ChoiceTree.bind, WorldCursor.ofState]
    cases world; simp_all
  | case10 world saved outer boundary fuel mem word words hw msg hs =>
    rw [meaning, ask_at, scriptAt_lift, hr outer.frame outer.params boundary (world.atMem mem)]
    simp only [consume, WorldCursor.atMem, hw, hs, ChoiceTree.bind, WorldCursor.ofState]
    cases world; simp_all
  | case11 world saved outer boundary fuel mem word words hw act after _ msg hs =>
    rw [meaning, ask_at, scriptAt_lift, hr outer.frame outer.params boundary (world.atMem mem)]
    simp only [consume, WorldCursor.atMem, hw, hs, ChoiceTree.bind]; rfl
  | case12 world saved outer boundary fuel mem word words hw act after _ vs e he hs
  | case14 world saved outer boundary fuel mem word words hw act after _ _ vs e he hs =>
    rw [meaning, ask_at, scriptAt_lift, hr outer.frame outer.params boundary (world.atMem mem)]
    simp only [consume, WorldCursor.atMem, hw, hs, ChoiceTree.bind, Except.mapError, afterResponse, he]; rfl
  | case13 world saved outer boundary fuel mem word words hw act after next vs env he hs ih
  | case15 world saved outer boundary fuel mem word words hw act after next _ vs _ env he hs ih =>
    rw [ih, meaning, meaning, ask_at, scriptAt_lift, hr outer.frame outer.params boundary (world.atMem mem)]
    simp only [consume, WorldCursor.atMem, hw, hs, ChoiceTree.bind, Except.mapError, afterResponse, he]; rfl

/-- The machine at entry returns the same choice tree as the callback-aware
reference semantics, including nested UB and exhaustion prefixes. -/
theorem entry_eq (quiet : QuietRules (d := d) (A := A) (N := N) (W := W) (ε := ε) (unit := unit))
    (M : Module d) (respond : Koan.Respond d (ScriptMonad A N W ε unit))
    (handler : Response d A N W unit) (hr : Implements M respond handler)
    (f : Func d) (args : HVector toType (f.params.map (·.2))) (fuel : Nat) (s : ScriptState A N W unit) :
    entry M handler f args fuel s = packScript <$>
      (f.run (interaction := .ofResponses respond) M args fuel).run.run s := by
  letI := CallInteraction.ofResponses respond
  rw [scriptAt_pack]
  unfold Func.run entry
  rw [scriptAt_bind]
  cases he : f.enter args.toDVals with
  | error e => rfl
  | ok p =>
    obtain ⟨ops,env⟩ := p
    dsimp only
    rw [drive_eq quiet M respond handler hr, meaning, controlSem,
      runOps_congr fuel f _ env ops (same_toEnv (agrees_ofEnv env))]
    change scriptAt _ _ _ = scriptAt (inFrame _ >>= _) _ _
    rw [scriptAt_bind, scriptAt_frame]
    congr 1; funext r t
    cases r with
    | ret p => cases p; rfl
    | fuelExhausted => rfl

end KoanRef.Machine.Callback
