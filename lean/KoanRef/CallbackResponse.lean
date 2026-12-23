import KoanRef.CallbackPause

namespace KoanRef.Machine.Callback

open Koan Memory Bindings

variable {d : Dialect} [TyDenote d.Ty] [DialectSignature d] [DecidableEq d.Ty] [DialectCall d]
  {A N W ε : Type} [DecidableEq N] {unit : N → Nat}
  [md : DialectDenote d (StateT (Memories N unit) (ChoiceTree ε))]
  [sd : DialectDenote d (ScriptMonad A N W ε unit)] [interaction : CallInteraction d (ScriptMonad A N W ε unit)]

omit md in
/-- Rebind the actual results at the declaration's result types, then give
its ordinary callers the fuel left by this particular exchange. -/
theorem afterExt_eq (M : Module d) (fr : Frame d) (vs : List (DVal d)) (n : Nat)
    (s : ScriptState A N W unit) (st : List (Wait d)) (bottom : Bottom d A N W ε unit) :
    scriptAt (afterExt M n fr.f fr.env.toEnv fr.o fr.os fr.s vs) s (kont M bottom st) =
      match fr.resume vs with
      | .error e => .pure (.ok (.error e), .ofState s)
      | .ok env => controlSem M bottom (.ofState s) st (.ops n fr.f env fr.os s.state.mem) := by
  unfold afterExt Frame.resume
  split
  · generalize hb : fr.env.bind fr.o.results vs _ = r
    cases r with
    | error e => rw [bind_error hb, liftExcept_error_bind]; rfl
    | ok env =>
      obtain ⟨hE, hag⟩ := bind_ok (agrees_toEnv fr.env) hb
      simp only [hE, liftExcept_ok_bind, controlSem]
      rw [runOps_congr n fr.f _ _ fr.os (same_toEnv hag)]
      rfl
  · rfl

/-- Resume the original call or enter the function selected by the world.
Both continuations retain the same script cursor and enclosing frames. -/
def afterResponse (M : Module d) (respond : Koan.Respond d (ScriptMonad A N W ε unit)) (outer : Suspended d)
    (fuel : Nat) (saved : List (Suspended d × Nat)) (how : CallResponse d) (s : ScriptState A N W unit) :
    ScriptTree d A N W ε unit :=
  match how with
  | .finish vs =>
    match outer.framing with
    | none =>
      match outer.frame.resume vs with
      | .error e => .pure (.ok (.error e), .ofState s)
      | .ok env => controlSem M (suspendedKont M respond saved) (.ofState s) outer.callers
          (.ops (min fuel outer.frame.n) outer.frame.f env outer.frame.os s.state.mem)
    | some (pads, slots) =>
      if vs.map (·.1) = outer.results then
        quietAt (.ofState s) ((leaveResults (m := StateT (Memories N unit) (ChoiceTree ε)) pads slots
            (fillSlots slots vs)).run s.state.mem) fun ws s' =>
          match outer.frame.resume ws with
          | .error e => .pure (.ok (.error e), .ofState s')
          | .ok env => controlSem M (suspendedKont M respond saved) (.ofState s') outer.callers
              (.ops (min fuel outer.frame.n) outer.frame.f env outer.frame.os s'.state.mem.exit)
      else .pure (.ok (stuck s!"@{outer.frame.s} gives values of types other than its call's result types"),
        .ofState s)
  | .invoke target vs =>
    match target.enter vs with
    | .error e => .pure (.ok (.error e), .ofState s)
    | .ok (ops, _) => controlSem M (suspendedKont M respond ((outer,fuel) :: saved)) (.ofState s) []
        (.slot none fuel target ops vs
          ((resultSlots (m := StateT (Memories N unit) (ChoiceTree ε)) target.resultAttrsAll
            target.results).run s.state.mem))

/-- One step of the relational exchange applied to an executable script.
Entering a callback here runs its ordinary body and, on return, asks the
same invocation for its next response. A framed call's final answer goes
through its places and leaves its frame. -/
theorem ask_at {select : d.Op → Bool}
    (quiet : QuietRules (d := d) (A := A) (N := N) (W := W) (ε := ε) (unit := unit) select) (M : Module d)
    (respond : Koan.Respond d (ScriptMonad A N W ε unit)) (outer : Suspended d)
    (fuel : Nat) (saved : List (Suspended d × Nat)) (boundary : CallBoundary d) (s : ScriptState A N W unit) :
    close M respond outer fuel boundary s (suspendedKont M respond saved) =
    scriptAt (ExceptT.lift (respond M outer.frame.s outer.params outer.results boundary))
      s (afterResponse M respond outer fuel saved) := by
  obtain ⟨fr, callers, params, results, framing⟩ := outer
  cases framing with
  | none =>
    simp only [close]
    rw [scriptAt_bind]
    unfold ask
    conv => lhs; rw [CallInteraction.exchange]
    rw [scriptAt_bind]
    congr 1; funext how state
    cases how with
    | finish vs => exact afterExt_eq ..
    | invoke target vs =>
      dsimp only
      rw [scriptAt_bind]
      dsimp only [afterResponse]
      unfold body
      cases he : target.enter vs with
      | error e => rw [Func.callWith_error he]; rfl
      | ok p =>
        obtain ⟨ops, _⟩ := p
        rw [callWith_ok_eq he, scriptAt_bind, (quiet.resultSlots _ _).at_]
        simp only [controlSem]
        refine quietAt_congr _ _ fun slots mem => ?_
        simp only [scriptAt_bind, scriptAt_frame]
        congr 1; funext a t
        cases fuel with
        | zero =>
          simp only [runOps_zero, scriptAt_pure]
          exact (kont_fuel (suspended_exhausts M respond saved) M callers _).trans
            (kont_fuel (suspended_exhausts M respond _) M _ _).symm
        | succ n =>
          congr 1; funext result out
          congr 1; funext result out
          cases result with
          | fuelExhausted => exact kont_fuel (suspended_exhausts M respond saved) M callers _
          | ret pair =>
            obtain ⟨vs,k⟩ := pair
            dsimp only [kont, suspendedKont, Nat.succ_sub_one, resume, scriptAt_pure, close]
            rw [CallInteraction.exchange_bound, scriptAt_bind]
            rfl
  | some p =>
    obtain ⟨pads, slots⟩ := p
    simp only [close]
    rw [scriptAt_bind]
    unfold ask
    conv => lhs; rw [CallInteraction.exchange]
    rw [scriptAt_bind]
    congr 1; funext how state
    cases how with
    | finish vs =>
      dsimp only [afterResponse]
      rw [scriptAt_pure]
      unfold leaveFramed
      by_cases h : vs.map (·.1) = results
      · simp only [h, ite_true]
        rw [scriptAt_bind, (quiet.leaveResults _ _ _).at_]
        refine quietAt_congr _ _ fun ws mem => ?_
        rw [scriptAt_pure]
        exact afterExt_eq ..
      · simp only [h, ite_false]
        rfl
    | invoke target vs =>
      dsimp only
      rw [scriptAt_bind]
      dsimp only [afterResponse]
      unfold body
      cases he : target.enter vs with
      | error e => rw [Func.callWith_error he]; rfl
      | ok p =>
        obtain ⟨ops, _⟩ := p
        rw [callWith_ok_eq he, scriptAt_bind, (quiet.resultSlots _ _).at_]
        simp only [controlSem]
        refine quietAt_congr _ _ fun slots mem => ?_
        simp only [scriptAt_bind, scriptAt_frame]
        congr 1; funext a t
        cases fuel with
        | zero =>
          simp only [runOps_zero, scriptAt_pure]
          rw [kont_fuel (suspended_exhausts M respond _) M _ t]
          exact kont_fuel (suspended_exhausts M respond saved) M callers _
        | succ n =>
          congr 1; funext result out
          congr 1; funext result out
          cases result with
          | fuelExhausted => exact kont_fuel (suspended_exhausts M respond saved) M callers _
          | ret pair =>
            obtain ⟨vs,k⟩ := pair
            dsimp only [kont, suspendedKont, Nat.succ_sub_one, resume, scriptAt_pure, close]
            rw [CallInteraction.exchange_bound, scriptAt_bind]
            rfl

end KoanRef.Machine.Callback
