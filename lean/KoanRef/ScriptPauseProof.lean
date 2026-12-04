import KoanRef.ScriptContinuation

namespace KoanRef.Machine

open Koan Memory Bindings

variable {d : Dialect} [TyDenote d.Ty] [DialectSignature d] [DecidableEq d.Ty] [DialectCall d]
  {A N W ε : Type} [DecidableEq N] {unit : N → Nat}
  [md : DialectDenote d (StateT (Memories N unit) (ChoiceTree ε))]
  [sd : DialectDenote d (ScriptMonad A N W ε unit)] [DialectExtCall d (ScriptMonad A N W ε unit)]

/-- Between world boundaries the dialect's executable rules use the ordinary
memory tree. This also preserves every freeze and floating-point choice. -/
structure QuietRules (select : d.Op → Bool := fun _ => false) : Prop where
  denote : ∀ o, select o = false → ∀ args, sd.denote o args = Script.liftMem (md.denote o args)
  exit : ∀ o args, sd.exit o args = Script.liftMem (md.exit o args)
  pick : ∀ o good args, sd.pick o good args = Script.liftMem (md.pick o good args)

/-- At a suspension the mathematical run yields its leaf, chooses a branch,
or hands the external call to the installed scripted semantics. -/
def Pause.scriptSem {select : d.Op → Bool} (M : Module d) (world : WorldCursor A N W) :
    Pause d ε (Memories N unit) (List (DVal d) × Memories N unit) select → ScriptTree d A N W ε unit
  | .stopped (.leaf (.ub r)) => .pure (.error (.ub r), world)
  | .stopped (.leaf (.noOutcome e)) => .noOutcome e
  | .stopped (.leaf (.ok r)) => .pure (.ok r, world)
  | .stopped (.choose w kd k) => .choose w kd fun b => (k b).1.scriptSem M world (k b).2
  | .operation n f env o os args S st _ => scriptAt
      (ExceptT.lift (sd.denote o.op args) >>= afterDenote M n f env.toEnv o os)
      (world.atMem S) (scriptKont M st)
  | .external fr args S st => scriptAt
      (ExceptT.lift (DialectExtCall.extCall fr.s args (returnTypes fr.o.op)) >>=
        afterExt M fr.n fr.f fr.env.toEnv fr.o fr.os fr.s) (world.atMem S) (scriptKont M st)

set_option maxHeartbeats 1200000 in
/-- Taking the machine's ordinary steps up to the next event or choice
preserves the scripted tree, including the caller held at each boundary. -/
theorem pause_scriptSem {select : d.Op → Bool} (quiet : QuietRules (d := d) (A := A) (N := N) (W := W) (ε := ε) (unit := unit) select)
    (M : Module d) (c : Cur d ε (Memories N unit)) (st : List (Frame d)) (world : WorldCursor A N W) :
    (pauseWith select M (fun vs _ S => (vs, S)) c st).scriptSem M world = c.scriptSem M world st := by
  fun_induction pauseWith select M (fun vs _ S => (vs, S)) c st with
  | case1 f env os S st =>
    simp only [Cur.scriptSem, runOps_zero]; exact (scriptKont_fuel (ε := ε) M st (world.atMem S)).symm
  | case2 n f env S st => simp only [Cur.scriptSem, runOps_nil]; rfl
  | case3 _ _ _ _ _ _ _ h => simp only [Cur.scriptSem, runOps_region h]; rfl
  | case4 _ _ _ _ _ _ _ h e ha =>
    simp only [Cur.scriptSem, runOps_operands (Bool.of_not_eq_true h) (args_error ha)]; rfl
  | case5 _ _ _ _ _ _ _ h args env' ha hT hos =>
    simp only [Cur.scriptSem, runOps_follows (Bool.of_not_eq_true h) (args_ok ha).1 hT hos]; rfl
  | case6 n f env o os S st h args env' ha hT hos ih =>
    rw [ih]
    simp only [Cur.scriptSem, runOps_exit (Bool.of_not_eq_true h) (args_ok ha).1 hT
      (Bool.of_not_eq_true hos), quiet.exit, scriptAt_bind, scriptAt_liftMem]
    congr 1; funext x s
    rw [afterExit_congr (runOps_congr n) f (args_ok ha).2]
  | case7 n f env o os S st h args env' ha hT hc hselected =>
    simp only [Pause.scriptSem, Cur.scriptSem, runOps_denote (Bool.of_not_eq_true h)
      (args_ok ha).1 (Bool.of_not_eq_true hT) hc, scriptAt_bind]
    congr 1; funext x s
    rw [afterDenote_congr (runOps_congr n) f (args_ok ha).2]
  | case8 n f env o os S st h args env' ha hT hc hquiet ih =>
    rw [ih]
    simp only [Cur.scriptSem, runOps_denote (Bool.of_not_eq_true h) (args_ok ha).1
      (Bool.of_not_eq_true hT) hc, quiet.denote _ (Bool.of_not_eq_true hquiet), scriptAt_bind, scriptAt_liftMem]
    congr 1; funext x s
    rw [afterDenote_congr (runOps_congr n) f (args_ok ha).2]
  | case9 n f env o os S st h args env' ha hT s hc ih =>
    rw [ih]
    simp only [Cur.scriptSem, runOps_fixed (Bool.of_not_eq_true h) (args_ok ha).1
      (Bool.of_not_eq_true hT) hc, callAt_congr (fun j _ => runOps_congr j) f (args_ok ha).2]
  | case10 n f env o os S st h args env' ha hT hc ih =>
    rw [ih]
    simp only [Cur.scriptSem, runOps_pick (Bool.of_not_eq_true h) (args_ok ha).1
      (Bool.of_not_eq_true hT) hc, quiet.pick, scriptAt_bind, scriptAt_liftMem]
    congr 1; funext x s
    rw [afterPick_congr (fun j _ => runOps_congr j) f (args_ok ha).2]
  | case11 _ _ _ _ _ _ _ _ _ _ hg hd => simp only [Cur.scriptSem, Pause.scriptSem, callAt_ext hg hd]
  | case12 _ _ _ _ _ _ _ _ _ _ hg hd =>
    simp only [Cur.scriptSem, callAt_noFunc hg (Bool.of_not_eq_true hd)]; rfl
  | case13 n f env o os s ts args S st g hg e he =>
    have hf := enter_fits g args
    rw [he] at hf
    simp only [Cur.scriptSem, callAt_enter hg hf.error]; rfl
  | case14 n f env o os s ts args S st g hg body genv he ih =>
    rw [ih]
    have hf := enter_fits g args
    rw [he] at hf
    obtain ⟨G, hG, hag⟩ := hf.ok
    simp only [Cur.scriptSem, callAt_call hg hG, scriptAt_bind, scriptAt_frame,
      runOps_congr n g _ _ body (same_toEnv hag)]
    rfl
  | case15 f env o os args st s S => exact (scriptKont_fuel (ε := ε) M st (world.atMem S)).symm
  | case16 _ _ _ _ _ _ _ _ _ ih => rw [ih]; rfl
  | case17 | case18 | case19 | case22 | case23 | case24 | case29 | case30 | case31 | case32 => rfl
  | case20 n f env o os st rs S env' hb ih =>
    rw [ih]
    obtain ⟨hE, hag⟩ := bindResults_ok (agrees_toEnv env) hb
    simp only [Cur.scriptSem, quietAt, afterDenote, hE, liftExcept_ok_bind,
      runOps_congr n f _ _ os (same_toEnv hag)]
  | case21 _ _ _ _ _ _ _ _ e hb =>
    simp only [Cur.scriptSem, quietAt, afterDenote, bindResults_error hb, liftExcept_error_bind]; rfl
  | case25 _ _ _ _ _ _ _ h ih =>
    rw [ih]; simp only [Cur.scriptSem, quietAt, afterExit, ite_eq_left h]; rfl
  | case26 _ _ _ _ _ _ _ h => simp only [Cur.scriptSem, quietAt, afterExit, ite_eq_right h]; rfl
  | case27 n f env o args st i S b env' hj ih =>
    rw [ih]
    have hf := jump_fits (agrees_toEnv env) f o.succs i
    rw [hj] at hf
    obtain ⟨E, hE, hag⟩ := hf.ok
    simp only [Cur.scriptSem, quietAt, afterExit, hE, liftExcept_ok_bind,
      runOps_congr n f _ _ b.body (same_toEnv hag)]
  | case28 n f env o args st i S e hj =>
    have hf := jump_fits (agrees_toEnv env) f o.succs i
    rw [hj] at hf
    simp only [Cur.scriptSem, quietAt, afterExit, hf.error, liftExcept_error_bind]; rfl
  | case33 vs k S fr st h env' hb ih =>
    rw [ih]
    obtain ⟨hE, hag⟩ := bind_ok (agrees_toEnv fr.env) hb
    simp only [Cur.scriptSem, scriptKont, afterCall, ite_eq_left h, hE, liftExcept_ok_bind,
      runOps_congr _ fr.f _ _ fr.os (same_toEnv hag)]
    rfl
  | case34 vs k S fr st h e hb =>
    simp only [Cur.scriptSem, scriptKont, afterCall, ite_eq_left h, bind_error hb, liftExcept_error_bind]; rfl
  | case35 vs k S fr st h => simp only [Cur.scriptSem, scriptKont, afterCall, ite_eq_right h]; rfl

end KoanRef.Machine
