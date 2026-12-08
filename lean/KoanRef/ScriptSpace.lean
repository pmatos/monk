import KoanRef.MachineBound
import KoanRef.ScriptMachine
import KoanRef.ScriptContinuation

/-!
# A chain of tail calls with a world

`KoanRef.MachineBound` bounds the waiting callers of the machine without a
world. This module follows the world-driven machine of
`KoanRef.ScriptMachine` through the stops that the world answers, up to the
first return: an internal choice and a selected operation. Neither adds a
caller, and `Pause.PopIn` names the return that ends the bound. A
declaration's answer is not followed: a chain of tail calls makes no call
that is not a tail call before its return.
-/

namespace KoanRef.Machine

open Koan Memory Bindings

variable {d : Dialect} [TyDenote d.Ty] [DialectSignature d] [DecidableEq d.Ty] [DialectCall d]
  {A N W ε : Type} [DecidableEq N] {u : N → Nat}
  [md : DialectDenote d (StateT (Memories N u) (ChoiceTree ε))]
  [sd : DialectDenote d (ScriptMonad A N W ε u)] [DialectExtCall d (ScriptMonad A N W ε u)]

/-- A run of a chain of tail calls with a world, up to the first pause that
returns: an internal choice, or a selected operation whose rule the world
answers, each taken from a chain state whose pause does not return
(`¬ Pause.PopIn`). The stack is the one the run started with; it is not a
premise of a step. -/
inductive ScriptChain (M : Module d) (respond : Respond d A N W u)
    (ops : OpHandler d A N W u) (P : Func d → Prop) (ws : List (Frame d))
    (world0 : WorldCursor A N W) (c0 : Cur d ε (Memories N u)) :
    WorldCursor A N W → Cur d ε (Memories N u) → List (Frame d) → Prop
  | start (hc : c0.ChainState (N := N) (u := u) (ε := ε) M P) :
      ScriptChain M respond ops P ws world0 c0 world0 c0 ws
  | choose (world : WorldCursor A N W) (c : Cur d ε (Memories N u)) (st : List (Frame d))
      {w : Nat} {kd : ChoiceKind} {k : BitVec w → Cur d ε (Memories N u) × List (Frame d)}
      (b : BitVec w) :
      ScriptChain M respond ops P ws world0 c0 world c st →
      c.ChainState (N := N) (u := u) (ε := ε) M P →
      pauseWith ops.select M (fun vs _ S => (vs, S)) c st = .stopped (.choose w kd k) →
      ¬ Pause.PopIn ops.select M c st →
      ScriptChain M respond ops P ws world0 c0 world (k b).1 (k b).2
  | operation (world : WorldCursor A N W) (c : Cur d ε (Memories N u)) (st : List (Frame d))
      {n : Nat} {f : Func d} {env : Bindings d} {o : Operation d} {os : List (Operation d)}
      {args : HVector toType (sig o.op)} {S : Memories N u} {stack : List (Frame d)}
      {selected : ops.select o.op = true} :
      ScriptChain M respond ops P ws world0 c0 world c st →
      c.ChainState (N := N) (u := u) (ε := ε) M P →
      pauseWith ops.select M (fun vs _ S => (vs, S)) c st =
        .operation n f env o os args S stack selected →
      ¬ Pause.PopIn ops.select M c st →
      ∀ (vs : HVector toType (returnTypes o.op)) (s : Script.State A (TraceState N u) W),
        ops.respond o.op selected args (world.atMem S) = (.ok vs, s) →
        ScriptChain M respond ops P ws world0 c0 (.ofState s)
          (.den n f env o os (.pure (vs, s.state.mem))) stack

omit sd [DialectExtCall d (ScriptMonad A N W ε u)] in
/-- Every state that the scripted machine reaches before the chain returns
keeps the stack that the run started with. -/
theorem scriptChain_stack {M : Module d} {respond : Respond d A N W u}
    {ops : OpHandler d A N W u} {P : Func d → Prop} (hM : Module.TailChain M P)
    (hpick : PickClosed (N := N) (u := u) (ε := ε) M P) {ws : List (Frame d)}
    {world0 : WorldCursor A N W} {c0 : Cur d ε (Memories N u)}
    {world : WorldCursor A N W} {c : Cur d ε (Memories N u)} {st : List (Frame d)}
    (h : ScriptChain M respond ops P ws world0 c0 world c st) : st = ws := by
  induction h with
  | start => rfl
  | choose world c st b _ hchain hpause hnopop ih =>
      rcases pauseWith_keepsChain hM hpick ops.select (fun vs _ S => (vs, S)) c st hchain with hk | hp
      · rw [hpause] at hk
        exact (hk b).1.trans ih
      · exact absurd hp hnopop
  | operation world c st _ hchain hpause hnopop vs s hres ih =>
      rcases pauseWith_keepsChain hM hpick ops.select (fun vs _ S => (vs, S)) c st hchain with hk | hp
      · rw [hpause] at hk
        exact hk.1.trans ih
      · exact absurd hp hnopop

omit sd [DialectExtCall d (ScriptMonad A N W ε u)] in
/-- Every state that the scripted machine reaches before the chain returns
runs a chain state. -/
theorem scriptChain_chain {M : Module d} {respond : Respond d A N W u}
    {ops : OpHandler d A N W u} {P : Func d → Prop} (hM : Module.TailChain M P)
    (hpick : PickClosed (N := N) (u := u) (ε := ε) M P) {ws : List (Frame d)}
    {world0 : WorldCursor A N W} {c0 : Cur d ε (Memories N u)}
    {world : WorldCursor A N W} {c : Cur d ε (Memories N u)} {st : List (Frame d)}
    (h : ScriptChain M respond ops P ws world0 c0 world c st) :
    c.ChainState (N := N) (u := u) (ε := ε) M P := by
  induction h with
  | start hc => exact hc
  | choose world c st b _ hchain hpause hnopop ih =>
      rcases pauseWith_keepsChain hM hpick ops.select (fun vs _ S => (vs, S)) c st hchain with hk | hp
      · rw [hpause] at hk
        exact (hk b).2
      · exact absurd hp hnopop
  | operation world c st _ hchain hpause hnopop vs s hres ih =>
      rcases pauseWith_keepsChain hM hpick ops.select (fun vs _ S => (vs, S)) c st hchain with hk | hp
      · rw [hpause] at hk
        show Cur.TailChainOps (N := N) (u := u) (ε := ε) M P _ _
        exact hk.2
      · exact absurd hp hnopop

end KoanRef.Machine
