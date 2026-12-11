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
  resultSlot : ∀ as t, sd.resultSlot as t = Script.liftMem (md.resultSlot as t)
  enterArg : ∀ as t x, sd.enterArg as t x = Script.liftMem (md.enterArg as t x)
  leaveResult : ∀ as t s x, sd.leaveResult as t s x = Script.liftMem (md.leaveResult as t s x)

namespace QuietRules

omit [DialectCall d] [DecidableEq N] [DialectExtCall d (ScriptMonad A N W ε unit)]

variable {select : d.Op → Bool}
  (quiet : QuietRules (d := d) (A := A) (N := N) (W := W) (ε := ε) (unit := unit) select)
include quiet

omit [DecidableEq d.Ty] in
/-- The slots of a call's results run as the memory tree does. -/
theorem resultSlots : ∀ (as : List (List Attr)) (ts : List d.Ty),
    QuietAs d (Koan.resultSlots (m := ScriptMonad A N W ε unit) as ts)
      (Koan.resultSlots (m := StateT (Memories N unit) (ChoiceTree ε)) as ts)
  | _ :: ass, _ :: ts => by
    simp only [Koan.resultSlots, quiet.resultSlot]
    exact (QuietAs.liftMem _).bind fun _ => (resultSlots ass ts).bind fun _ => QuietAs.pureVal _
  | [], _ => QuietAs.pureVal _
  | _ :: _, [] => QuietAs.pureVal _

omit [DecidableEq d.Ty] in
/-- What a callee receives for its arguments runs as the memory tree does. -/
theorem enterArgs : ∀ (as : List (List Attr)) (vs : List (DVal d)),
    QuietAs d (Koan.enterArgs (m := ScriptMonad A N W ε unit) as vs)
      (Koan.enterArgs (m := StateT (Memories N unit) (ChoiceTree ε)) as vs)
  | _ :: ass, ⟨_, _⟩ :: vs => by
    simp only [Koan.enterArgs, quiet.enterArg]
    exact (QuietAs.liftMem _).bind fun _ => (enterArgs ass vs).bind fun _ => QuietAs.pureVal _
  | [], _ => QuietAs.pureVal _
  | _ :: _, [] => QuietAs.pureVal _

/-- A call's results run as the memory tree does. -/
theorem leaveResults : ∀ (as : List (List Attr)) (slots : List (Option (DVal d))) (vs : List (DVal d)),
    QuietAs d (Koan.leaveResults (m := ScriptMonad A N W ε unit) as slots vs)
      (Koan.leaveResults (m := StateT (Memories N unit) (ChoiceTree ε)) as slots vs)
  | _ :: ass, slots, ⟨_, _⟩ :: vs => by
    simp only [Koan.leaveResults, quiet.leaveResult]
    exact (QuietAs.liftMem _).bind fun _ => (leaveResults ass slots.tail vs).bind fun _ => QuietAs.pureVal _
  | [], _, _ => QuietAs.pureVal _
  | _ :: _, _, [] => QuietAs.pureVal _

end QuietRules

namespace Callback

variable [interaction : CallInteraction d (ScriptMonad A N W ε unit)] {R : Type}

/-- Observe a pause relative to its enclosing continuation. The caller
supplies the terminal result and the transfer at a declaration. A selected
operation runs the dialect's installed scripted rule in the current frame. -/
def pauseAt {select : d.Op → Bool} (M : Module d) (bottom : Bottom d A N W ε unit) (world : WorldCursor A N W)
    (returned : R → ScriptTree d A N W ε unit)
    (external : Frame d → List (DVal d) → Memories N unit → List (Wait d) → ScriptTree d A N W ε unit) :
    Pause d ε (Memories N unit) R select → ScriptTree d A N W ε unit
  | .stopped (.leaf (.ub r)) => .pure (.error (.ub r), world)
  | .stopped (.leaf (.noOutcome e)) => .noOutcome e
  | .stopped (.leaf (.ok (.error e))) => .pure (.ok (.error e), world)
  | .stopped (.leaf (.ok (.ok .fuelExhausted))) => fuelLeaf world
  | .stopped (.leaf (.ok (.ok (.ret r)))) => returned r
  | .stopped (.choose w kd next) => .choose w kd fun b => controlSem M bottom world (next b).2 (next b).1
  | .external fr args mem st => external fr args mem st
  | .operation n f env o os args mem st _ => scriptAt
      (ExceptT.lift (sd.denote o.op args) >>= afterDenote M n f env.toEnv o os) (world.atMem mem) (kont M bottom st)

omit [DialectExtCall d (ScriptMonad A N W ε unit)] in
set_option maxHeartbeats 1200000 in
/-- Ordinary instructions, choices, calls and returns preserve the mathematical
continuation, for either a program return or the return to a suspended callback.
A selected operation's installed scripted rule, resumed with the same
continuation, is that continuation's next step. -/
theorem pauseAt_eq {select : d.Op → Bool}
    (quiet : QuietRules (d := d) (A := A) (N := N) (W := W) (ε := ε) (unit := unit) select)
    (M : Module d) (bottom : Bottom d A N W ε unit) (h : bottom.exhausts)
    (world : WorldCursor A N W) (fin : List (DVal d) → Nat → Memories N unit → R)
    (returned : R → ScriptTree d A N W ε unit)
    (extRule : Frame d → List (DVal d) → Memories N unit → List (Wait d) → ScriptTree d A N W ε unit)
    (ret : ∀ vs k mem, returned (fin vs k mem) = bottom (.ret (vs,k)) (world.atMem mem))
    (ext : ∀ n f env o os name {ts} (args : HVector toType ts) mem st,
      M.func? name = none → M.declares name ts (returnTypes o.op) = true →
      extRule ⟨n,f,env,o,os,name⟩ args.toDVals mem st =
        scriptAt (callAt M n f env.toEnv o os name args) (world.atMem mem) (kont M bottom st))
    (c : Cur d ε (Memories N unit)) (st : List (Wait d)) :
    pauseAt M bottom world returned extRule (pauseWith select M fin c st) = controlSem M bottom world st c := by
  fun_induction pauseWith select M fin c st with
  | case1 f env os S st =>
    simp only [controlSem, runOps_zero]; exact (kont_fuel h M st (world.atMem S)).symm
  | case2 n f env S st => simp only [controlSem, runOps_nil]; rfl
  | case3 _ _ _ _ _ _ _ h => simp only [controlSem, runOps_region h]; rfl
  | case4 _ _ _ _ _ _ _ h e ha =>
    simp only [controlSem, runOps_operands (Bool.of_not_eq_true h) (args_error ha)]; rfl
  | case5 _ _ _ _ _ _ _ h args env' ha hT hos =>
    simp only [controlSem, runOps_follows (Bool.of_not_eq_true h) (args_ok ha).1 hT hos]; rfl
  | case6 n f env o os S st h args env' ha hT hos hc ih =>
    rw [ih]
    simp only [controlSem, runOps_exit (Bool.of_not_eq_true h) (args_ok ha).1 hT
      (Bool.of_not_eq_true hos) hc, quiet.exit, scriptAt_bind, scriptAt_liftMem]
    congr 1; funext x s
    rw [afterExit_congr (runOps_congr n) f (args_ok ha).2]
  | case7 n f env o os S st h args env' ha hT hos s hc ih =>
    rw [ih]
    simp only [controlSem, runOps_tail (Bool.of_not_eq_true h) (args_ok ha).1 hT
      (Bool.of_not_eq_true hos) hc]
  | case8 n f env o os S st h args env' ha hT hos hc ih =>
    rw [ih]
    simp only [controlSem, runOps_tailPick (Bool.of_not_eq_true h) (args_ok ha).1 hT
      (Bool.of_not_eq_true hos) hc, quiet.pick, scriptAt_bind, scriptAt_liftMem]
    rfl
  | case9 n f env o os S st h args env' ha hT hc hselected =>
    simp only [pauseAt, controlSem, runOps_denote (Bool.of_not_eq_true h) (args_ok ha).1
      (Bool.of_not_eq_true hT) hc, scriptAt_bind]
    congr 1; funext x s
    rw [afterDenote_congr (runOps_congr n) f (args_ok ha).2]
  | case10 n f env o os S st h args env' ha hT hc hquiet ih =>
    rw [ih]
    simp only [controlSem, runOps_denote (Bool.of_not_eq_true h) (args_ok ha).1
      (Bool.of_not_eq_true hT) hc, quiet.denote _ (Bool.of_not_eq_true hquiet), scriptAt_bind, scriptAt_liftMem]
    congr 1; funext x s
    rw [afterDenote_congr (runOps_congr n) f (args_ok ha).2]
  | case11 n f env o os S st h args env' ha hT s hc ih =>
    rw [ih]
    simp only [controlSem, runOps_fixed (Bool.of_not_eq_true h) (args_ok ha).1
      (Bool.of_not_eq_true hT) hc, callAt_congr (fun j _ => runOps_congr j) f (args_ok ha).2]
  | case12 n f env o os S st h args env' ha hT hc ih =>
    rw [ih]
    simp only [controlSem, runOps_pick (Bool.of_not_eq_true h) (args_ok ha).1
      (Bool.of_not_eq_true hT) hc, quiet.pick, scriptAt_bind, scriptAt_liftMem]
    congr 1; funext x s
    rw [afterPick_congr (fun j _ => runOps_congr j) f (args_ok ha).2]
  | case13 n f env o os s ts args S st hg hd => exact ext n f env o os s args S st hg hd
  | case14 _ _ _ _ _ _ _ _ _ _ hg hd =>
    simp only [controlSem, callAt_noFunc hg (Bool.of_not_eq_true hd)]; rfl
  | case15 n f env o os s ts args S st g hg e he =>
    have hf := enter_fits g args
    rw [he] at hf
    simp only [controlSem, callAt_enter hg hf.error]; rfl
  | case16 n f env o os s ts args S st g hg body genv he ih =>
    rw [ih]
    have hf := enter_fits g args
    rw [he] at hf
    obtain ⟨G, hG, -⟩ := hf.ok
    simp only [controlSem, callAt_call hg hG, scriptAt_bind, (quiet.resultSlots _ _).at_]
    refine quietAt_congr _ _ fun slots mem => ?_
    simp only [scriptAt_frame, scriptAt_bind]
    rfl
  | case17 f env o os args st s S => exact (kont_fuel h M st (world.atMem S)).symm
  | case18 _ _ _ _ _ _ _ _ _ ih => rw [ih]; rfl
  | case34 => exact ret ..
  | case19 | case20 | case21 | case24 | case25 | case26 | case31 | case32 | case33 => rfl
  | case22 n f env o os st rs S env' hb ih =>
    rw [ih]
    obtain ⟨hE, hag⟩ := bindResults_ok (agrees_toEnv env) hb
    simp only [controlSem, quietAt, afterDenote, hE, liftExcept_ok_bind,
      runOps_congr n f _ _ os (same_toEnv hag)]
  | case23 _ _ _ _ _ _ _ _ e hb =>
    simp only [controlSem, quietAt, afterDenote, bindResults_error hb, liftExcept_error_bind]; rfl
  | case27 _ _ _ _ _ _ _ h ih =>
    rw [ih]; simp only [controlSem, quietAt, afterExit, ite_eq_left h]; rfl
  | case28 _ _ _ _ _ _ _ h => simp only [controlSem, quietAt, afterExit, ite_eq_right h]; rfl
  | case29 n f env o args st i S b env' hj ih =>
    rw [ih]
    have hf := jump_fits (agrees_toEnv env) f o.succs i
    rw [hj] at hf
    obtain ⟨E, hE, hag⟩ := hf.ok
    simp only [controlSem, quietAt, afterExit, hE, liftExcept_ok_bind,
      runOps_congr n f _ _ b.body (same_toEnv hag)]
  | case30 n f env o args st i S e hj =>
    have hf := jump_fits (agrees_toEnv env) f o.succs i
    rw [hj] at hf
    simp only [controlSem, quietAt, afterExit, hf.error, liftExcept_error_bind]; rfl
  | case35 vs k S w st ih =>
    rw [ih]
    simp only [controlSem, kont, leaveRet, scriptAt_bind, (quiet.leaveResults _ _ _).at_]
    rfl
  | case36 n f s ts cargs S st hg => simp only [controlSem, tailAt_noFunc hg]; rfl
  | case37 n f s ts cargs S st g hg hr e he =>
    have hf := enter_fits g cargs
    rw [he] at hf
    simp only [controlSem, tailAt_enter hg hr hf.error]; rfl
  | case38 n f s ts cargs S st g hg hr body genv he ih =>
    rw [ih]
    have hf := enter_fits g cargs
    rw [he] at hf
    obtain ⟨G, hG, -⟩ := hf.ok
    simp only [controlSem, tailAt_tail hg hr hG, scriptAt_tail, scriptAt_bind,
      (quiet.enterArgs _ _).at_]
    rfl
  | case39 n f s ts cargs S st g hg hr => simp only [controlSem, tailAt_results hg hr]; rfl
  | case40 f ts cargs st s S => exact (kont_fuel h M st (world.atMem S)).symm
  | case41 _ _ _ _ _ _ _ ih => rw [ih]; rfl
  | case45 caller n g body args st slots S ih =>
    rw [ih]
    simp only [controlSem, quietAt, (quiet.enterArgs _ _).at_]
    rfl
  | case49 n g body st args S ih =>
    rw [ih]
    simp only [controlSem, quietAt, runOps_congr n g _ _ body (same_toEnv (agrees_ofEnv _))]
  | case53 w k st vs S hc ih =>
    rw [ih]
    simp only [controlSem, quietAt, hc, resume, scriptAt_pure]
    rfl
  | case54 w k st vs S fr hc h env' hb ih =>
    rw [ih]
    obtain ⟨hE, hag⟩ := bind_ok (agrees_toEnv fr.env) hb
    simp only [controlSem, quietAt, hc, resume, afterCall, ite_eq_left h, hE, liftExcept_ok_bind,
      runOps_congr _ fr.f _ _ fr.os (same_toEnv hag)]
    rfl
  | case55 w k st vs S fr hc h e hb =>
    simp only [controlSem, quietAt, hc, resume, afterCall, ite_eq_left h, bind_error hb,
      liftExcept_error_bind]; rfl
  | case56 w k st vs S fr hc h =>
    simp only [controlSem, quietAt, hc, resume, afterCall, ite_eq_right h]; rfl
  | case42 | case43 | case44 | case46 | case47 | case48 | case50 | case51 | case52
    | case57 | case58 | case59 => rfl

end Callback

/-- A stopped program returns directly to its observer. An external call
saves its caller while the installed scripted semantics answers. A selected
operation runs the installed scripted rule and resumes in its own frame. -/
def Pause.scriptSem {select : d.Op → Bool} (M : Module d) (world : WorldCursor A N W) :
    Pause d ε (Memories N unit) (List (DVal d) × Memories N unit) select → ScriptTree d A N W ε unit :=
  Callback.pauseAt M (rootBottom (ε := ε) (unit := unit)) world
    (fun r : List (DVal d) × Memories N unit => .pure (.ok (.ok (.ret r)), world))
    (fun fr args mem st => scriptAt
      (ExceptT.lift (DialectExtCall.extCall fr.s args (returnTypes fr.o.op)) >>= afterExt M fr.n fr.f fr.env.toEnv fr.o fr.os fr.s)
      (world.atMem mem) (scriptKont M st))

/-- Running ordinary instructions up to the next event or choice preserves the scripted tree,
including the caller held at a selected operation. -/
theorem pause_scriptSem {select : d.Op → Bool}
    (quiet : QuietRules (d := d) (A := A) (N := N) (W := W) (ε := ε) (unit := unit) select)
    (M : Module d) (c : Cur d ε (Memories N unit)) (st : List (Wait d)) (world : WorldCursor A N W) :
    (pauseWith select M (fun vs _ S => (vs, S)) c st).scriptSem M world = c.scriptSem M world st := by
  apply Callback.pauseAt_eq quiet M _ (fun _ => rfl) world _ _ _ (fun _ _ _ => rfl)
  intro n f env o os name ts args mem st hg hd
  rw [callAt_ext hg hd]

end KoanRef.Machine
