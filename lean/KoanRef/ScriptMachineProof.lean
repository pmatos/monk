import KoanRef.ScriptPauseProof

namespace KoanRef.Machine

open Koan Memory Bindings

variable {d : Dialect} [TyDenote d.Ty] {A N W ε α : Type} {unit : N → Nat}

/-- The state-and-choice tree of a lifted script computation, with a
continuation only on successful responses. -/
theorem scriptAt_lift (x : ScriptMonad A N W ε unit α) (s : ScriptState A N W unit)
    (k : α → ScriptState A N W unit → ScriptTree d A N W ε unit) :
    scriptAt (ExceptT.lift x) s k = (x.run s).bind fun
      | (.ok a, t) => k a t
      | (.error e, t) => .pure (.error e, .ofState t) := by
  unfold scriptAt
  change ((x.run s).bind _).bind _ = _
  rw [ChoiceTree.bind_assoc]
  congr 1
  funext p
  rcases p with ⟨(_ | _), t⟩ <;> rfl

variable [DialectSignature d] [DecidableEq d.Ty] [DialectCall d] [DecidableEq N]
  [md : DialectDenote d (StateT (Memories N unit) (ChoiceTree ε))]
  [sd : DialectDenote d (ScriptMonad A N W ε unit)] [DialectExtCall d (ScriptMonad A N W ε unit)]

omit md in
/-- The machine's efficient rebinding of the SSA results resumes exactly
where `Func.runOps` does after an external declaration. -/
theorem scriptAt_afterExt (M : Module d) (fr : Frame d) (vs : List (DVal d))
    (s : ScriptState A N W unit) (st : List (Frame d)) :
    scriptAt (afterExt M fr.n fr.f fr.env.toEnv fr.o fr.os fr.s vs) s (scriptKont (ε := ε) M st) =
      match fr.resume vs with
      | .error e => .pure (.ok (.error e), .ofState s)
      | .ok env => (Cur.ops fr.n fr.f env fr.os s.state.mem).scriptSem M (.ofState s) st := by
  unfold afterExt Frame.resume
  split
  · generalize hb : fr.env.bind fr.o.results vs _ = r
    cases r with
    | error e => rw [bind_error hb, liftExcept_error_bind]; rfl
    | ok env =>
      obtain ⟨hE, hag⟩ := bind_ok (agrees_toEnv fr.env) hb
      simp only [hE, liftExcept_ok_bind, Cur.scriptSem, Callback.controlSem]
      rw [runOps_congr fr.n fr.f _ _ fr.os (same_toEnv hag)]
      rfl
  · rfl

omit md in
/-- An ordinary terminal result reaches the program’s outer observer. -/
theorem terminal_scriptSem (M : Module d) (world : WorldCursor A N W)
    (r : Except Stuck (Result (List (DVal d) × Memories N unit))) :
    (Pause.stopped (.leaf (.ok r))).scriptSem (ε := ε) M world = .pure (.ok r,world) := by
  rcases r with (_|(_|_)) <;> rfl

/-- The fast declaration loop and the scripted interpreter have the same
choice tree from every machine state, including suspended callers. -/
theorem scriptDrive_eq (quiet : QuietRules (d := d) (A := A) (N := N) (W := W) (ε := ε) (unit := unit))
    (M : Module d) (respond : Respond d A N W unit)
    (hr : ∀ g args rs s, (DialectExtCall.extCall (d := d) (m := ScriptMonad A N W ε unit) g args rs).run s =
      .pure (respond g args rs s)) (c : Cur d ε (Memories N unit)) (st : List (Frame d))
    (world : WorldCursor A N W) : scriptDrive M respond c st world = c.scriptSem M world st := by
  fun_induction scriptDrive M respond c st world with
  | case1 => rename_i c st world r hp; rw [← pause_scriptSem quiet, hp]; rfl
  | case2 => rename_i c st world e hp; rw [← pause_scriptSem quiet, hp]; rfl
  | case3 => rename_i c st world r hp; rw [← pause_scriptSem quiet, hp, terminal_scriptSem]
  | case4 => rename_i c st world w kd k hp ih; rw [← pause_scriptSem quiet, hp]; exact congrArg (ChoiceTree.choose w kd) (funext ih)
  | case5 => rename_i c st world fr args S stack hp e out he; rw [← pause_scriptSem quiet, hp]; simp only [Pause.scriptSem, Callback.pauseAt, scriptAt_bind, scriptAt_lift, hr, he, ChoiceTree.bind]
  | case6 => rename_i c st world fr args S stack hp out vs e hb he; rw [← pause_scriptSem quiet, hp]; simp only [Pause.scriptSem, Callback.pauseAt, scriptAt_bind, scriptAt_lift, hr, he, ChoiceTree.bind, scriptAt_afterExt, hb]
  | case7 => rename_i c st world fr args S stack hp out vs env hb he ih; rw [ih, ← pause_scriptSem quiet M c st world, hp]; simp only [Pause.scriptSem, Callback.pauseAt, scriptAt_bind, scriptAt_lift, hr, he, ChoiceTree.bind, scriptAt_afterExt, hb]

end KoanRef.Machine
