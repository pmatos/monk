import KoanRef.CallbackSpace
import KoanRef.ScriptMachine

/-!
The callback space bound asks the world's own cursor (#222): the operation
step of `CallbackChain` responds at `world.atMem mem`, so a scripted
operation whose answer is the script's next word is covered. An empty script
is just the cursor with no pending word; it is not built into the relation.
-/

namespace KoanTest.CallbackBound

open Koan Memory KoanRef KoanRef.Machine KoanRef.Machine.Callback

/- A cursor with one pending word keeps it when the response is asked. -/
/- A cursor with one pending word keeps it when the response is asked. -/
#guard (((⟨[], [true], []⟩ : WorldCursor Unit Unit Bool).atMem
  (Memories.empty : Memories Unit (fun _ => 0))).remaining == [true])

/- A cursor with no pending word has none. -/
/- A cursor with no pending word has none. -/
#guard (((⟨[], ([] : List Bool), []⟩ : WorldCursor Unit Unit Bool).atMem
  (Memories.empty : Memories Unit (fun _ => 0))).remaining == ([] : List Bool))

/- The relation's operation step responds at the machine's own cursor: a
cursor with a pending word is a state the relation includes, and the world it
goes on with is the response's state. -/
theorem callbackChain_operation_at_cursor {d : Dialect} [TyDenote d.Ty]
    [DialectSignature d] [DecidableEq d.Ty] [DialectCall d]
    {A N W ε : Type} [DecidableEq N] {u : N → Nat}
    [DialectDenote d (StateT (Memories N u) (ChoiceTree ε))]
    {mod : Module d} {respond : Respond d A N W u} {handler : Response d A N W u}
    {ops : OpHandler d A N W u} {P : Func d → Prop} {ws : List (Frame d)}
    {saved : List (Suspended d × Nat)} {world : WorldCursor A N W}
    {c : Cur d ε (Memories N u)} {st : List (Frame d)} {n : Nat} {f : Func d}
    {env : Bindings d} {o : Operation d} {os : List (Operation d)}
    {args : HVector toType (sig o.op)} {S : Memories N u} {stack : List (Frame d)}
    {selected : ops.select o.op = true}
    (h : CallbackChain (ε := ε) mod respond handler ops P ws saved world (.program c st))
    (hchain : c.ChainState (N := N) (u := u) (ε := ε) mod P)
    (hpause : pauseWith ops.select mod (fun vs _ S => (vs, S)) c st =
      .operation n f env o os args S stack selected)
    (hnopop : ¬ Pause.PopIn ops.select mod c st)
    (vs : HVector toType (returnTypes o.op))
    (s : Script.State A (TraceState N u) W)
    (hres : ops.respond o.op selected args (world.atMem S) = (.ok vs, s)) :
    CallbackChain (ε := ε) mod respond handler ops P ws saved (WorldCursor.ofState s)
      (.program (.den n f env o os (.pure (vs, s.state.mem))) stack) :=
  CallbackChain.operation world c st h hchain hpause hnopop vs s hres

end KoanTest.CallbackBound
