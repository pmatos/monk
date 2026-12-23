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
def consume (handler : Response d A N W unit) (fr : Frame d) (params results : List d.Ty)
    (boundary : CallBoundary d) (s : ScriptState A N W unit) :
    Except Script.Fault (CallResponse d) × ScriptState A N W unit :=
  match s.remaining with
  | [] => (.error (.misfit s!"there is no answer for the call to @{fr.s}"), s)
  | word :: words =>
    match handler fr params results boundary word s.state with
    | .error msg => (.error (.misfit msg), s)
    | .ok (how, act, after) => (how.mapError Script.Fault.ub, ⟨after,words,act :: s.revActs⟩)

def Implements (M : Module d) (respond : Koan.Respond d (ScriptMonad A N W ε unit))
    (handler : Response d A N W unit) : Prop := ∀ fr params results boundary s,
  (respond M fr.s params results boundary).run s = .pure (consume handler fr params results boundary s)

/-- The mathematical continuation of a running program or a suspended
world invocation. Both carry the same ordinary and callback frames. -/
def meaning (M : Module d) (respond : Koan.Respond d (ScriptMonad A N W ε unit))
    (world : WorldCursor A N W) (saved : List (Suspended d × Nat)) : Control d N ε unit → ScriptTree d A N W ε unit :=
  letI := CallInteraction.ofResponses respond
  fun
  | .program c callers => controlSem M (suspendedKont M respond saved) world callers c
  | .respond outer boundary fuel mem =>
    close M respond outer fuel boundary (world.atMem mem) (suspendedKont M respond saved)

/-- The fast machine's whole tree is the reference semantics, even when
an external call holds multiple nested functions and pending responses. -/
theorem drive_eq (ops : OpHandler d A N W unit)
    (hop : ops.Agrees (ε := ε))
    (quiet : QuietRules (d := d) (A := A) (N := N) (W := W) (ε := ε) (unit := unit) ops.select)
    (M : Module d) (respond : Koan.Respond d (ScriptMonad A N W ε unit))
    (handler : Response d A N W unit) (hr : Implements M respond handler)
    (c : Control d N ε unit) (world : WorldCursor A N W) (saved : List (Suspended d × Nat)) :
    drive M handler c world saved ops = meaning M respond world saved c := by
  letI := CallInteraction.ofResponses respond
  fun_induction drive M handler c world saved ops with
  | case1 world saved c st fr args mem stack hp hnone ih =>
    rw [ih, meaning, ← pause_eq respond quiet M _ (suspended_exhausts M respond saved), hp]
    simp only [meaning, pauseSem, pauseAt, externalSem, hnone]
  | case2 world saved c st fr args mem stack hp e hsome ih =>
    rw [meaning, ← pause_eq respond quiet M _ (suspended_exhausts M respond saved), hp]
    simp only [pauseSem, pauseAt, externalSem, hsome]
    refine quietAt_congr _ _ fun slots m => quietAt_congr _ _ fun args' m' => ?_
    rw [ih]; rfl
  | case3 => rename_i world saved c st w kd k hp ih
             rw [meaning, ← pause_eq respond quiet M _ (suspended_exhausts M respond saved), hp]
             exact congrArg (ChoiceTree.choose w kd) (funext ih)
  | case4 | case5 | case6 | case7 =>
    rename_i world saved c st hp
    rw [meaning, ← pause_eq respond quiet M _ (suspended_exhausts M respond _), hp]; rfl
  | case8 => rename_i hp
             rw [meaning, ← pause_eq respond quiet M _ (suspended_exhausts M respond []), hp]; rfl
  | case9 => rename_i hp ih
             rw [ih, meaning, ← pause_eq respond quiet M _ (suspended_exhausts M respond _), hp]; rfl
  | case10 =>
    rename_i world saved c st n f env o os args mem stack selected hp e s hres
    rw [meaning, ← pause_eq respond quiet M _ (suspended_exhausts M respond saved), hp]
    simp only [pauseSem, pauseAt, scriptAt_bind, scriptAt_lift, hop _ selected, hres, ChoiceTree.bind]
  | case11 =>
    rename_i world saved c st n f env o os args mem stack selected hp vs s hres ih
    rw [ih, meaning, meaning, ← pause_eq respond quiet M _ (suspended_exhausts M respond saved) c st world, hp]
    simp only [pauseSem, pauseAt, controlSem, scriptAt_bind, scriptAt_lift, hop _ selected, hres,
      ChoiceTree.bind, quietAt]
    rfl
  | case12 world saved outer boundary fuel mem hw =>
    rw [meaning, ask_at quiet, scriptAt_lift, hr outer.frame outer.params outer.results boundary (world.atMem mem)]
    simp only [consume, WorldCursor.atMem, hw, ChoiceTree.bind, WorldCursor.ofState]
    cases world; simp_all
  | case13 world saved outer boundary fuel mem word words hw msg hs =>
    rw [meaning, ask_at quiet, scriptAt_lift, hr outer.frame outer.params outer.results boundary (world.atMem mem)]
    simp only [consume, WorldCursor.atMem, hw, hs, ChoiceTree.bind, WorldCursor.ofState]
    cases world; simp_all
  | case14 world saved outer boundary fuel mem word words hw act after next msg hs =>
    rw [meaning, ask_at quiet, scriptAt_lift, hr outer.frame outer.params outer.results boundary (world.atMem mem)]
    simp only [consume, WorldCursor.atMem, hw, hs, ChoiceTree.bind]; rfl
  | case15 world saved outer boundary fuel mem word words hw act after next vs hf e he hs =>
    rw [meaning, ask_at quiet, scriptAt_lift, hr outer.frame outer.params outer.results boundary (world.atMem mem)]
    simp only [consume, WorldCursor.atMem, hw, hs, ChoiceTree.bind, Except.mapError, afterResponse, hf, he]; rfl
  | case19 world saved outer boundary fuel mem word words hw act after next target vs e he hs =>
    rw [meaning, ask_at quiet, scriptAt_lift, hr outer.frame outer.params outer.results boundary (world.atMem mem)]
    simp only [consume, WorldCursor.atMem, hw, hs, ChoiceTree.bind, Except.mapError, afterResponse, he]; rfl
  | case16 world saved outer boundary fuel mem word words hw act after next vs hf env he hs ih =>
    rw [ih, meaning, meaning, ask_at quiet, scriptAt_lift,
      hr outer.frame outer.params outer.results boundary (world.atMem mem)]
    simp only [consume, WorldCursor.atMem, hw, hs, ChoiceTree.bind, Except.mapError, afterResponse, hf, he]; rfl
  | case20 world saved outer boundary fuel mem word words hw act after next target vs body env he hs ih =>
    rw [ih, meaning, meaning, ask_at quiet, scriptAt_lift,
      hr outer.frame outer.params outer.results boundary (world.atMem mem)]
    simp only [consume, WorldCursor.atMem, hw, hs, ChoiceTree.bind, Except.mapError, afterResponse, he]; rfl
  | case17 world saved outer boundary fuel mem word words hw act after next vs pads slots hf h hs ih =>
    rw [meaning, ask_at quiet, scriptAt_lift, hr outer.frame outer.params outer.results boundary (world.atMem mem)]
    simp only [consume, WorldCursor.atMem, hw, hs, ChoiceTree.bind, Except.mapError, afterResponse, hf, h,
      ite_true]
    refine quietAt_congr _ _ fun ws m => ?_
    cases outer.frame.resume ws with
    | error e => rfl
    | ok env => dsimp only; rw [ih]; rfl
  | case18 world saved outer boundary fuel mem word words hw act after next vs pads slots hf h hs =>
    rw [meaning, ask_at quiet, scriptAt_lift, hr outer.frame outer.params outer.results boundary (world.atMem mem)]
    simp only [consume, WorldCursor.atMem, hw, hs, ChoiceTree.bind, Except.mapError, afterResponse, hf, h,
      ite_false]
    rfl

/-- The machine at entry returns the same choice tree as the callback-aware
reference semantics, including nested UB and exhaustion prefixes. -/
theorem entry_eq (ops : OpHandler d A N W unit)
    (hop : ops.Agrees (ε := ε))
    (quiet : QuietRules (d := d) (A := A) (N := N) (W := W) (ε := ε) (unit := unit) ops.select)
    (M : Module d) (respond : Koan.Respond d (ScriptMonad A N W ε unit))
    (handler : Response d A N W unit) (hr : Implements M respond handler)
    (f : Func d) (args : HVector toType (f.params.map (·.2))) (fuel : Nat) (s : ScriptState A N W unit) :
    entry M handler f args fuel s ops = packScript <$>
      (f.run (interaction := .ofResponses respond) M args fuel).run.run s := by
  letI := CallInteraction.ofResponses respond
  rw [scriptAt_pack]
  unfold Func.run entry
  cases he : f.enter args.toDVals with
  | error e =>
    rw [Func.callWith_error he, scriptAt_bind]
    rfl
  | ok p =>
    obtain ⟨body, _⟩ := p
    dsimp only
    rw [drive_eq ops hop quiet M respond handler hr, meaning, controlSem]
    change _ = scriptAt (Func.callWith _ f args.toDVals >>= Machine.finish) s _
    rw [callWith_ok_eq he, bind_assoc, scriptAt_bind, (quiet.resultSlots _ _).at_]
    refine quietAt_congr _ _ fun slots mem => ?_
    simp only [scriptAt_bind, scriptAt_frame]
    congr 1; funext a t
    congr 1; funext r t
    show scriptAt _ t (fun r' t' => scriptAt (resume M none r') (scriptExit t') (kont M (suspendedKont M respond []) [])) = _
    congr 1; funext r t
    cases r with
    | ret p => cases p; rfl
    | fuelExhausted => rfl

end KoanRef.Machine.Callback
