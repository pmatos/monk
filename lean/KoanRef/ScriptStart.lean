import KoanRef.ScriptMachineProof

namespace KoanRef.Machine

open Koan Memory Bindings

variable {d : Dialect} [TyDenote d.Ty] {A N W ε : Type} {unit : N → Nat}

/-- The stateful reference interpreter's result in the form observed by the
machine: only a returned value exposes its memories; every finish exposes
the cursor of the world. -/
def packScript (p : Except Script.Fault (Except Stuck (Result (List (DVal d)))) × ScriptState A N W unit) :
    ScriptFinish d A N W unit :=
  let (r, s) := p
  (Script.packResult s.state.mem r, .ofState s)

theorem scriptAt_pack (x : ExceptT Stuck (ScriptMonad A N W ε unit) (Result (List (DVal d))))
    (s : ScriptState A N W unit) :
    packScript <$> x.run.run s = scriptAt x s (fun r t => .pure (packScript (.ok (.ok r), t))) := by
  change (x.run.run s).bind _ = _
  unfold scriptAt
  congr 1
  funext p
  rcases p with ⟨(_ | (_ | _)), t⟩ <;> rfl

variable [DialectSignature d] [DecidableEq d.Ty] [DialectCall d] [DecidableEq N]
  [md : DialectDenote d (StateT (Memories N unit) (ChoiceTree ε))]
  [sd : DialectDenote d (ScriptMonad A N W ε unit)] [DialectExtCall d (ScriptMonad A N W ε unit)]

/-- The scripted machine from the entry of a function: the slots of its
results, then its ordinary frame, entered before its first instruction and
before its first event. -/
def scriptEntry (M : Module d) (respond : Respond d A N W unit) (f : Func d)
    (args : HVector toType (f.params.map (·.2))) (fuel : Nat) (s : ScriptState A N W unit)
    (ops : OpHandler d A N W unit := .none) :
    ScriptTree d A N W ε unit :=
  match f.enter args.toDVals with
  | .error e => .pure (.ok (.error e), .ofState s)
  | .ok (b, _) => scriptDrive M respond (.slot none fuel f b args.toDVals
      ((resultSlots (m := StateT (Memories N unit) (ChoiceTree ε)) f.resultAttrsAll f.results).run
        s.state.mem)) [] (.ofState s) ops

omit sd [DialectExtCall d (ScriptMonad A N W ε unit)] in
/-- Entering a function preserves the guarantee that every UB carries its trace. -/
theorem scriptEntry_tracksUB (M : Module d) (respond : Respond d A N W unit)
    (f : Func d) (args : HVector toType (f.params.map (·.2))) (fuel : Nat)
    (s : ScriptState A N W unit) (reason : String) (ops : OpHandler d A N W unit := .none) :
    ¬ (scriptEntry (ε := ε) M respond f args fuel s ops).toSet (.ub reason) := by
  unfold scriptEntry
  split
  · simp [ChoiceTree.toSet]
  · exact scriptDrive_tracksUB M respond _ _ _ reason ops

/-- The machine at entry gives exactly the reference interpreter's tree,
including values and memories at returns, diagnostics, prior observations
at UB or exhaustion, and the script cursor on every path. -/
theorem scriptEntry_eq (ops : OpHandler d A N W unit)
    (hop : ops.Agrees (ε := ε))
    (quiet : QuietRules (d := d) (A := A) (N := N) (W := W) (ε := ε) (unit := unit) ops.select)
    (M : Module d) (respond : Respond d A N W unit)
    (hr : ∀ g args rs s, (DialectExtCall.extCall (d := d) (m := ScriptMonad A N W ε unit) g args rs).run s =
      .pure (respond g args rs s)) (f : Func d) (args : HVector toType (f.params.map (·.2)))
    (fuel : Nat) (s : ScriptState A N W unit) :
    scriptEntry M respond f args fuel s ops = packScript <$>
      (f.run (m := ScriptMonad A N W ε unit) M args fuel).run.run s := by
  rw [scriptAt_pack]
  unfold Func.run scriptEntry
  cases he : f.enter args.toDVals with
  | error e =>
    rw [Func.callWith_error he, scriptAt_bind]
    rfl
  | ok p =>
    obtain ⟨b, env⟩ := p
    dsimp only
    rw [scriptDrive_eq ops hop quiet M respond hr, Cur.scriptSem, Callback.controlSem]
    change _ = scriptAt (Func.callWith _ f args.toDVals >>= finish) s _
    rw [callWith_ok_eq he, bind_assoc, scriptAt_bind, (quiet.resultSlots _ _).at_]
    refine quietAt_congr _ _ fun slots mem => ?_
    simp only [scriptAt_bind, scriptAt_frame]
    congr 1; funext a t
    congr 1; funext r t
    show scriptAt _ t (fun r' t' => scriptAt (resume M none r') (scriptExit t') (Callback.kont M rootBottom [])) = _
    congr 1; funext r t
    cases r with
    | ret p => cases p; rfl
    | fuelExhausted => rfl

end KoanRef.Machine
