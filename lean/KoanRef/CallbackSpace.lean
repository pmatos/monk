import KoanRef.MachineBound
import KoanRef.CallbackMachine
import KoanRef.CallbackContinuation

/-!
# The space of a chain of tail calls with callbacks

`KoanRef.MachineBound` bounds the waiting callers of the machine without a
world; `KoanRef.ScriptSpace` follows the world-driven machine through a
declaration's answer. This module counts the frames of the callback machine
of `KoanRef.CallbackMachine`, whose `suspended` list holds the callers of
each declaration that a callback runs under.

The measure is the flattened list of every caller that waits: the caller of
each function that waits in the running program, none where a callback or
the run's first function has no koan caller, then for each suspended
invocation its own frame and the callers that waited below it (`space`). The world's transitions act on it
exactly: a declaration adds its caller frame, a finished call removes it, a
callback parks the invocation's frame and callers without changing the flat
list, and a program that returns into a suspension drops its own callers
and keeps the parked frames (`space_external`, `space_finish`,
`space_invoke`, `space_return`). While a chain of tail calls runs in the
program, the program's callers are exactly its base stack `ws`, so the
whole space is `ws` followed by the parked frames (`callbackChain_space`).
-/

namespace KoanRef.Machine.Callback

open Koan Memory

variable {d : Dialect} [TyDenote d.Ty] [DialectSignature d] [DecidableEq d.Ty] [DialectCall d]
  {A N W ε : Type} [DecidableEq N] {u : N → Nat}
  [DialectDenote d (StateT (Memories N u) (ChoiceTree ε))]

/-- The callers of the functions that wait. -/
def Wait.callers (st : List (Wait d)) : List (Option (Frame d)) := st.map (·.caller)

/-- The callers that wait in a control: the running program's, or the
suspended invocation's own frame and the callers below it. -/
def Control.frames : Control d N ε u → List (Option (Frame d))
  | .program _ callers => Wait.callers callers
  | .respond outer .. => some outer.frame :: Wait.callers outer.callers

/-- The callers that wait in the suspended invocations, the innermost
first: each invocation's own frame and the callers below it. -/
def Suspended.frames : List (Suspended d × Nat) → List (Option (Frame d))
  | [] => []
  | (s, _) :: rest => some s.frame :: Wait.callers s.callers ++ Suspended.frames rest

/-- The callers that the callback machine holds: the running program's,
then every suspended invocation's frame and its callers. -/
def space (c : Control d N ε u) (saved : List (Suspended d × Nat)) : List (Option (Frame d)) :=
  Control.frames c ++ Suspended.frames saved

omit [DecidableEq d.Ty] [DialectCall d] [DecidableEq N] [DialectDenote d (StateT (Memories N u) (ChoiceTree ε))] in
/-- The running program's frames are its callers. -/
theorem space_program {c : Cur d ε (Memories N u)} {callers : List (Wait d)}
    {saved : List (Suspended d × Nat)} :
    space (Control.program c callers : Control d N ε u) saved =
      Wait.callers callers ++ Suspended.frames saved := rfl

omit [DecidableEq d.Ty] [DialectCall d] [DecidableEq N] [DialectDenote d (StateT (Memories N u) (ChoiceTree ε))] in
/-- A suspension holds its own frame above the callers below it. -/
theorem space_respond {outer : Suspended d} {boundary : CallBoundary d} {fuel : Nat}
    {mem : Memories N u} {saved : List (Suspended d × Nat)} :
    space (ε := ε) (Control.respond (ε := ε) outer boundary fuel mem) saved =
      some outer.frame :: Wait.callers outer.callers ++ Suspended.frames saved := rfl

omit [DecidableEq d.Ty] [DialectCall d] [DecidableEq N] [DialectDenote d (StateT (Memories N u) (ChoiceTree ε))] in
/-- A declaration that the world answers adds exactly its caller frame:
the frame that the pause holds, then the program's callers that waited
below it. -/
theorem space_external {c : Cur d ε (Memories N u)} {callers stack : List (Wait d)}
    {saved : List (Suspended d × Nat)} {fr : Frame d} {params results : List d.Ty}
    {framing : Option (List (List Attr) × List (Option (DVal d)))}
    {boundary : CallBoundary d} {fuel : Nat} {mem : Memories N u}
    (hstack : callers = stack) :
    space (ε := ε) (Control.respond (ε := ε) ⟨fr, stack, params, results, framing⟩ boundary fuel mem) saved =
      some fr :: space (Control.program c callers) saved := by
  subst hstack
  rfl

omit [DecidableEq d.Ty] [DialectCall d] [DecidableEq N] [DialectDenote d (StateT (Memories N u) (ChoiceTree ε))] in
/-- A callback invocation parks the invocation's frame and callers: the
flat space of the suspended list and of the fresh program's empty stack is
the responder's space. -/
theorem space_invoke {c : Cur d ε (Memories N u)} {outer : Suspended d} {fuel : Nat}
    {boundary : CallBoundary d} {mem : Memories N u}
    {saved : List (Suspended d × Nat)} :
    space (Control.program c ([] : List (Wait d))) ((outer, fuel) :: saved) =
      space (ε := ε) (Control.respond (ε := ε) outer boundary fuel mem) saved := by
  simp [space, Control.frames, Suspended.frames, Wait.callers]

omit [DecidableEq d.Ty] [DialectCall d] [DecidableEq N] [DialectDenote d (StateT (Memories N u) (ChoiceTree ε))] in
/-- A world answer that finishes a call removes exactly the invocation's
frame: the program goes on with the callers that waited below it. -/
theorem space_finish {c : Cur d ε (Memories N u)} {outer : Suspended d} {fuel : Nat}
    {boundary : CallBoundary d} {mem : Memories N u}
    {saved : List (Suspended d × Nat)} :
    space (ε := ε) (Control.respond (ε := ε) outer boundary fuel mem) saved =
      some outer.frame :: space (Control.program c outer.callers) saved := by
  simp [space, Control.frames]

omit [DecidableEq d.Ty] [DialectCall d] [DecidableEq N] [DialectDenote d (StateT (Memories N u) (ChoiceTree ε))] in
/-- A program that returns into a suspended invocation drops its own
callers and keeps the parked frames. -/
theorem space_return {outer : Suspended d} {fuel : Nat}
    {boundary : CallBoundary d} {mem : Memories N u}
    {more : List (Suspended d × Nat)} :
    space (ε := ε) (Control.respond (ε := ε) outer boundary fuel mem) more =
      Suspended.frames ((outer, fuel) :: more) := by
  simp [space, Control.frames, Suspended.frames, Wait.callers]

/-- A run of a chain of tail calls in a callback program, up to the first
pause that returns: an internal choice or a selected operation, taken from a
chain state whose pause does not return (`¬ Pause.PopIn`), with the
suspended list unchanged. The program's stack is the one the run started
with; it is not a premise of a step. -/
inductive CallbackChain (mod : Module d) (respond : Respond d A N W u)
    (handler : Response d A N W u) (ops : OpHandler d A N W u) (P : Func d → Prop)
    (ws : List (Wait d)) (saved : List (Suspended d × Nat)) :
    WorldCursor A N W → Control d N ε u → Prop
  | start (world : WorldCursor A N W) {c : Cur d ε (Memories N u)}
      (hc : c.ChainState (N := N) (u := u) (ε := ε) mod P) :
      CallbackChain mod respond handler ops P ws saved world (.program c ws)
  | choose (world : WorldCursor A N W) (c : Cur d ε (Memories N u)) (st : List (Wait d))
      {w : Nat} {kd : ChoiceKind}
      {k : BitVec w → Cur d ε (Memories N u) × List (Wait d)} (b : BitVec w) :
      CallbackChain mod respond handler ops P ws saved world (.program c st) →
      c.ChainState (N := N) (u := u) (ε := ε) mod P →
      pauseWith ops.select mod (fun vs _ S => (vs, S)) c st = .stopped (.choose w kd k) →
      ¬ Pause.PopIn ops.select mod c st →
      CallbackChain mod respond handler ops P ws saved world (.program (k b).1 (k b).2)
  | operation (world : WorldCursor A N W) (c : Cur d ε (Memories N u)) (st : List (Wait d))
      {n : Nat} {f : Func d}
      {env : Bindings d} {o : Operation d} {os : List (Operation d)}
      {args : HVector toType (sig o.op)} {S : Memories N u} {stack : List (Wait d)}
      {selected : ops.select o.op = true} :
      CallbackChain mod respond handler ops P ws saved world (.program c st) →
      c.ChainState (N := N) (u := u) (ε := ε) mod P →
      pauseWith ops.select mod (fun vs _ S => (vs, S)) c st =
        .operation n f env o os args S stack selected →
      ¬ Pause.PopIn ops.select mod c st →
      ∀ (vs : HVector toType (returnTypes o.op)) (s : Script.State A (TraceState N u) W),
        ops.respond o.op selected args (world.atMem S) = (.ok vs, s) →
        CallbackChain mod respond handler ops P ws saved (WorldCursor.ofState s)
          (.program (.den n f env o os (.pure (vs, s.state.mem))) stack)

/-- While a chain of tail calls runs in a callback program before its
return, the program's stack is the chain's base stack. -/
theorem callbackChain_stack {mod : Module d} {respond : Respond d A N W u}
    {handler : Response d A N W u} {ops : OpHandler d A N W u} {P : Func d → Prop}
    (hM : Module.TailChain mod P) (hpick : PickClosed (N := N) (u := u) (ε := ε) mod P)
    {ws : List (Wait d)} {saved : List (Suspended d × Nat)}
    {world : WorldCursor A N W} {ctrl : Control d N ε u}
    (h : CallbackChain mod respond handler ops P ws saved world ctrl) :
    ∃ c st, ctrl = .program c st ∧ st = ws := by
  induction h with
  | start world hc => exact ⟨_, _, rfl, rfl⟩
  | choose world c st b _ hchain hpause hnopop ih =>
      obtain ⟨c', st', heq, hst⟩ := ih
      cases heq
      rcases pauseWith_keepsChain hM hpick ops.select (fun vs _ S => (vs, S)) c st hchain with hk | hp
      · rw [hpause] at hk
        exact ⟨_, _, rfl, (hk b).1.trans hst⟩
      · exact absurd hp hnopop
  | operation world c st _ hchain hpause hnopop vs s hres ih =>
      obtain ⟨c', st', heq, hst⟩ := ih
      cases heq
      rcases pauseWith_keepsChain hM hpick ops.select (fun vs _ S => (vs, S)) c st hchain with hk | hp
      · rw [hpause] at hk
        exact ⟨_, _, rfl, hk.1.trans hst⟩
      · exact absurd hp hnopop

/-- While a chain of tail calls runs in a callback program before its
return, the program runs a chain state. -/
theorem callbackChain_chain {mod : Module d} {respond : Respond d A N W u}
    {handler : Response d A N W u} {ops : OpHandler d A N W u} {P : Func d → Prop}
    (hM : Module.TailChain mod P) (hpick : PickClosed (N := N) (u := u) (ε := ε) mod P)
    {ws : List (Wait d)} {saved : List (Suspended d × Nat)}
    {world : WorldCursor A N W} {ctrl : Control d N ε u}
    (h : CallbackChain mod respond handler ops P ws saved world ctrl) :
    ∃ c st, ctrl = .program c st ∧ c.ChainState (N := N) (u := u) (ε := ε) mod P := by
  induction h with
  | start world hc => exact ⟨_, _, rfl, hc⟩
  | choose world c st b _ hchain hpause hnopop ih =>
      obtain ⟨c', st', heq, _⟩ := ih
      cases heq
      rcases pauseWith_keepsChain hM hpick ops.select (fun vs _ S => (vs, S)) c st hchain with hk | hp
      · rw [hpause] at hk
        exact ⟨_, _, rfl, (hk b).2⟩
      · exact absurd hp hnopop
  | operation world c st _ hchain hpause hnopop vs s hres ih =>
      obtain ⟨c', st', heq, _⟩ := ih
      cases heq
      rcases pauseWith_keepsChain hM hpick ops.select (fun vs _ S => (vs, S)) c st hchain with hk | hp
      · rw [hpause] at hk
        exact ⟨_, _, rfl, hk.2⟩
      · exact absurd hp hnopop

/-- While a chain of tail calls runs in a callback program before its
return, the whole space is the chain's base stack followed by the frames
that the suspended invocations hold. -/
theorem callbackChain_space {mod : Module d} {respond : Respond d A N W u}
    {handler : Response d A N W u} {ops : OpHandler d A N W u} {P : Func d → Prop}
    (hM : Module.TailChain mod P) (hpick : PickClosed (N := N) (u := u) (ε := ε) mod P)
    {ws : List (Wait d)} {saved : List (Suspended d × Nat)}
    {world : WorldCursor A N W} {ctrl : Control d N ε u}
    (h : CallbackChain mod respond handler ops P ws saved world ctrl) :
    ∃ c', ctrl = .program c' ws ∧
      c'.ChainState (N := N) (u := u) (ε := ε) mod P ∧
      space ctrl saved = Wait.callers ws ++ Suspended.frames saved := by
  obtain ⟨c, st, heq, hst⟩ := callbackChain_stack hM hpick h
  cases heq
  obtain ⟨c', st', heq', hc⟩ := callbackChain_chain hM hpick h
  cases heq'
  exact ⟨c, by rw [hst], hc, by rw [hst]; simp [space, Control.frames]⟩

end KoanRef.Machine.Callback
