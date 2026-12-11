import KoanRef.MachineChain

/-!
# The pause of a chain of tail calls

`KoanRef.MachineChain` states the chain of tail calls. This module proves
that a pause from a chain state keeps its stack and its chain, unless the
pause returns: `pauseWith_keepsChain`.

The return is detected by `Pause.PopIn`, an inductive predicate on the
state that the pause runs and its stack. Its `ret` rule is a `.ret` state
whose callers are not empty, whose types match its caller's, and whose
results bind: the step of the machine that pops a caller. The other rules
follow the recursion of `pauseWith` to it. So `PopIn` names the event
independently of the resulting stack; a state that does not satisfy it
cannot shrink the stack. A bound that follows a run until that event is in
`KoanRef.MachineBound`.
-/

namespace KoanRef.Machine

open Koan Memory Bindings

variable {d : Dialect} [TyDenote d.Ty] [DialectSignature d] {ε : Type}
  {N : Type} [DecidableEq N] {u : N → Nat} [DecidableEq d.Ty] [DialectCall d]
  [DialectDenote d (StateT (Memories N u) (ChoiceTree ε))] {R : Type}

/-- The pause from `(c, st)` returns: its recursion reaches a `.ret` state
with a caller waiting, of the returned values' types, whose results bind.
That is the step of the machine that pops the caller below; before it, no
step of the pause changes the stack. The other rules follow `pauseWith`'s
recursion to that step, so a state outside `PopIn` cannot shrink the stack
in its pause. -/
inductive Pause.PopIn (select : d.Op → Bool) (M : Module d) :
    Cur d ε (Memories N u) → List (Frame d) → Prop
  | ret {vs : List (DVal d)} {k : Nat} {S : Memories N u} {fr : Frame d}
      {st : List (Frame d)} {env' : Bindings d}
      (hvs : vs.map (·.1) = returnTypes fr.o.op)
      (hb : fr.env.bind fr.o.results vs
        "an op names a number of results other than it gives" = .ok env') :
      PopIn select M (.ret vs k S) (fr :: st)
  | ops_ex {n : Nat} {f : Func d} {env : Bindings d} {o : Operation d}
      {os : List (Operation d)} {S : Memories N u} {st : List (Frame d)}
      {args : HVector toType (sig o.op)} {env' : Bindings d}
      (hcore : ¬ o.ownsCoreRegion = true)
      (ha : env.args (sig o.op) o.operands = .ok (args, env'))
      (hT : isTerminator o.op = true) (hcal : callee? o.op = none)
      (h : PopIn select M
        (.ex n f env' o args ((DialectDenote.exit (m := StateT (Memories N u) (ChoiceTree ε))
          o.op args).run S)) st) :
      PopIn select M (.ops (n + 1) f env (o :: os) S) st
  | ops_tail {n : Nat} {f : Func d} {env : Bindings d} {o : Operation d}
      {os : List (Operation d)} {S : Memories N u} {st : List (Frame d)}
      {args : HVector toType (sig o.op)} {env' : Bindings d} {s : Name}
      (hcore : ¬ o.ownsCoreRegion = true)
      (ha : env.args (sig o.op) o.operands = .ok (args, env'))
      (hT : isTerminator o.op = true) (hcal : callee? o.op = some (.fixed s))
      (h : PopIn select M (.tail n f s args S) st) :
      PopIn select M (.ops (n + 1) f env (o :: os) S) st
  | ops_tpk {n : Nat} {f : Func d} {env : Bindings d} {o : Operation d}
      {os : List (Operation d)} {S : Memories N u} {st : List (Frame d)}
      {args : HVector toType (sig o.op)} {env' : Bindings d}
      (hcore : ¬ o.ownsCoreRegion = true)
      (ha : env.args (sig o.op) o.operands = .ok (args, env'))
      (hT : isTerminator o.op = true) (hcal : callee? o.op = some .picked)
      (h : PopIn select M (.tpk n f args.tail
        ((DialectDenote.pick (m := StateT (Memories N u) (ChoiceTree ε)) o.op
          (M.tailCallable (sig o.op).tail f.results f.resultAttrsAll) args).run S)) st) :
      PopIn select M (.ops (n + 1) f env (o :: os) S) st
  | ops_den {n : Nat} {f : Func d} {env : Bindings d} {o : Operation d}
      {os : List (Operation d)} {S : Memories N u} {st : List (Frame d)}
      {args : HVector toType (sig o.op)} {env' : Bindings d}
      (hcore : ¬ o.ownsCoreRegion = true)
      (ha : env.args (sig o.op) o.operands = .ok (args, env'))
      (hT : ¬ isTerminator o.op = true)
      (hcal : callee? o.op = none) (hsel : ¬ select o.op = true)
      (h : PopIn select M
        (.den n f env' o os ((DialectDenote.denote (m := StateT (Memories N u) (ChoiceTree ε))
          o.op args).run S)) st) :
      PopIn select M (.ops (n + 1) f env (o :: os) S) st
  | den_ops {n : Nat} {f : Func d} {env : Bindings d} {o : Operation d}
      {os : List (Operation d)} {rs : HVector toType (returnTypes o.op)}
      {S : Memories N u} {st : List (Frame d)} {env' : Bindings d}
      (hb : env.bindResults o.results rs
        "an op names a number of results other than it gives" = .ok env')
      (h : PopIn select M (.ops n f env' os S) st) :
      PopIn select M (.den n f env o os (.pure (rs, S))) st
  | ex_ret {n : Nat} {f : Func d} {env : Bindings d} {o : Operation d}
      {args : HVector toType (sig o.op)} {k : Nat} {S : Memories N u}
      {st : List (Frame d)} (hsig : sig o.op = f.results)
      (h : PopIn select M (.ret args.toDVals k S) st) :
      PopIn select M (.ex n f env o args (.pure (.ret, S))) st
  | ex_goto {n : Nat} {f : Func d} {env : Bindings d} {o : Operation d}
      {args : HVector toType (sig o.op)} {i : Nat} {S : Memories N u}
      {st : List (Frame d)} {b : Block d} {env' : Bindings d}
      (hj : Bindings.jump f env o.succs i = .ok (b, env'))
      (h : PopIn select M (.ops n f env' b.body S) st) :
      PopIn select M (.ex n f env o args (.pure (.goto i, S))) st
  | tail_ops {n : Nat} {f : Func d} {s : Name} {ts : List d.Ty}
      {cargs : HVector toType ts} {S : Memories N u} {st : List (Frame d)}
      {g : Func d} {body : List (Operation d)} {genv : Bindings d}
      (hg : M.func? s = some g) (hres : g.results = f.results)
      (he : Bindings.enter g cargs = .ok (body, genv))
      (h : PopIn select M (.ops n g genv body S.exit.enter) st) :
      PopIn select M (.tail n f s cargs S) st
  | tpk_tail {n : Nat} {f : Func d} {ts : List d.Ty} {cargs : HVector toType ts}
      {s : Name} {S : Memories N u} {st : List (Frame d)}
      (h : PopIn select M (.tail n f s cargs S) st) :
      PopIn select M (.tpk (n + 1) f cargs (.pure (s, S))) st

/-- What a pause from a chain state with the stack `st` does, unless it
returns: every state that a choice goes on to keeps exactly `st` waiting and
runs a chain state; an external call and an operation keep `st` below the
caller they carry; and an operation's ops keep the chain. -/
def Pause.KeepsChain (M : Module d) (P : Func d → Prop) (st : List (Frame d))
    {select : d.Op → Bool} : Pause d ε (Memories N u) R select → Prop
  | .stopped (.choose _ _ k) =>
      ∀ b, (k b).2 = st ∧ (k b).1.ChainState (N := N) (u := u) (ε := ε) M P
  | .stopped (.leaf _) => True
  | .external _ _ _ stack => stack = st
  | .operation _ f _ _o os _ _ stack _ =>
      stack = st ∧ Cur.TailChainOps (N := N) (u := u) (ε := ε) M P f os

end KoanRef.Machine

namespace KoanRef.Machine

open Koan Memory Bindings

variable {d : Dialect} [TyDenote d.Ty] [DialectSignature d] {ε : Type}
  {N : Type} [DecidableEq N] {u : N → Nat} [DecidableEq d.Ty] [DialectCall d]
  [DialectDenote d (StateT (Memories N u) (ChoiceTree ε))] {R : Type}

/-- The rule that picks a tail call's callee returns only functions that `P`
holds of, along every path of its choice tree, whenever it picks at all. -/
def PickClosed (M : Module d) (P : Func d → Prop) : Prop :=
  ∀ f, P f → ∀ b ∈ f.blocks, ∀ o ∈ b.body,
    ∀ (args : HVector toType (sig o.op)) (S : Memories N u),
    callee? o.op = some .picked →
      ChoiceTree.Picks M P
        ((DialectDenote.pick (m := StateT (Memories N u) (ChoiceTree ε)) o.op
          (M.tailCallable (sig o.op).tail f.results f.resultAttrsAll) args).run S)

set_option maxHeartbeats 400000 in
/-- In a chain of tail calls, a pause from a chain state keeps its stack and
its chain, unless the pause returns: `PopIn` names the return independently
of the stack that results. -/
theorem pauseWith_keepsChain {M : Module d} {P : Func d → Prop} (hM : Module.TailChain M P)
    (hpick : PickClosed (N := N) (u := u) (ε := ε) M P)
    (select : d.Op → Bool) (fin : List (DVal d) → Nat → Memories N u → R)
    (c : Cur d ε (Memories N u)) (st : List (Frame d))
    (hchain : c.ChainState (N := N) (u := u) (ε := ε) M P) :
    (pauseWith select M fin c st).KeepsChain M P st ∨
      Pause.PopIn select M c st := by
  fun_induction pauseWith select M fin c st with
  | case1 => exact Or.inl trivial
  | case2 => exact Or.inl trivial
  | case3 => exact Or.inl trivial
  | case4 => exact Or.inl trivial
  | case5 => exact Or.inl trivial
  | case6 n f env o os S st h args env' ha hT hos hcal ih =>
      exact Or.imp id (Pause.PopIn.ops_ex h ha hT hcal) (ih hchain.1)
  | case7 n f env o os S st h args env' ha hT hos s hcal ih =>
      exact Or.imp id (Pause.PopIn.ops_tail h ha hT hcal)
        (ih ⟨hchain.1, fun g hg => hchain.2.2.1 o (List.mem_cons_self ..) s g hT hcal hg⟩)
  | case8 n f env o os S st h args env' ha hT hos hcal ih =>
      exact Or.imp id (Pause.PopIn.ops_tpk h ha hT hcal)
        (ih ⟨hchain.1, hchain.2.2.2 o (List.mem_cons_self ..) args S hcal⟩)
  | case9 n f env o os S st h args env' ha hT hcal hsel =>
      exact Or.inl ⟨rfl, ⟨hchain.1, (fun o' ho' => hchain.2.1 o' (List.mem_cons_of_mem o ho')),
        (fun o' ho' s' g' hT' hcal' hg => hchain.2.2.1 o' (List.mem_cons_of_mem o ho') s' g' hT' hcal' hg),
        (fun o' ho' args' S' hcal' => hchain.2.2.2 o' (List.mem_cons_of_mem o ho') args' S' hcal')⟩⟩
  | case10 n f env o os S st h args env' ha hT hnt hquiet ih =>
      exact Or.imp id (Pause.PopIn.ops_den h ha hT hnt hquiet)
        (ih ⟨hchain.1, (fun o' ho' => hchain.2.1 o' (List.mem_cons_of_mem o ho')),
        (fun o' ho' s' g' hT' hcal' hg => hchain.2.2.1 o' (List.mem_cons_of_mem o ho') s' g' hT' hcal' hg),
        (fun o' ho' args' S' hcal' => hchain.2.2.2 o' (List.mem_cons_of_mem o ho') args' S' hcal')⟩)
  | case11 n f env o os S st h args env' ha hT s hcal ih =>
      have hnone := hchain.2.1 o (List.mem_cons_self ..) (Bool.of_not_eq_true hT)
      rw [hnone] at hcal
      cases hcal
  | case12 n f env o os S st h args env' ha hT hcal ih =>
      have hnone := hchain.2.1 o (List.mem_cons_self ..) (Bool.of_not_eq_true hT)
      rw [hnone] at hcal
      cases hcal
  | case13 => exact False.elim hchain
  | case14 => exact False.elim hchain
  | case15 => exact False.elim hchain
  | case16 => exact False.elim hchain
  | case17 => exact False.elim hchain
  | case18 => exact False.elim hchain
  | case19 => exact False.elim hchain
  | case20 => exact False.elim hchain
  | case21 => exact False.elim hchain
  | case22 n f env o os st rs S env' hb ih =>
      exact Or.imp id (Pause.PopIn.den_ops hb) (ih hchain)
  | case23 => exact Or.inl trivial
  | case24 => exact Or.inl trivial
  | case25 => exact Or.inl trivial
  | case26 n f env o os st w c k => exact Or.inl (fun b => ⟨rfl, hchain⟩)
  | case27 n f env o args S st hsig ih =>
      exact Or.imp id (Pause.PopIn.ex_ret hsig) (ih trivial)
  | case28 => exact Or.inl trivial
  | case29 n f env o args st i S b env' hj ih =>
      exact Or.imp id (Pause.PopIn.ex_goto hj)
        (ih ⟨hchain, (fun o' ho' => hM.noCall f hchain b (jump_mem hj) o' ho'),
        (fun o' ho' s' g' hT' hcal' hg => hM.fixed f hchain b (jump_mem hj) o' ho' s' g' hT' hcal' hg),
        (fun o' ho' args' S' hcal' => hpick f hchain b (jump_mem hj) o' ho' args' S' hcal')⟩)
  | case30 => exact Or.inl trivial
  | case31 => exact Or.inl trivial
  | case32 => exact Or.inl trivial
  | case33 n f env o args w c k => exact Or.inl (fun b => ⟨rfl, hchain⟩)
  | case34 => exact Or.inl trivial
  | case35 vs k S fr st h env' hb ih => exact Or.inr (Pause.PopIn.ret h hb)
  | case36 => exact Or.inl trivial
  | case37 => exact Or.inl trivial
  | case38 => exact Or.inl trivial
  | case39 => exact Or.inl trivial
  | case40 n f s ts cargs S st g hg hr body genv he ih =>
      obtain ⟨b, hb, rfl⟩ := enter_mem he
      exact Or.imp id (Pause.PopIn.tail_ops hg hr he)
        (ih ⟨hchain.2 g hg, (fun o' ho' => hM.noCall g (hchain.2 g hg) b hb o' ho'),
        (fun o' ho' s' g' hT' hcal' hg' => hM.fixed g (hchain.2 g hg) b hb o' ho' s' g' hT' hcal' hg'),
        (fun o' ho' args' S' hcal' => hpick g (hchain.2 g hg) b hb o' ho' args' S' hcal')⟩)
  | case41 => exact Or.inl trivial
  | case42 => exact Or.inl trivial
  | case43 f ts cargs st s S n ih =>
      exact Or.imp id Pause.PopIn.tpk_tail
        (ih ⟨hchain.1, by simpa [ChoiceTree.Picks, ChoiceTree.All] using hchain.2⟩)
  | case44 => exact Or.inl trivial
  | case45 => exact Or.inl trivial
  | case46 n f cargs w c k => exact Or.inl (fun b => ⟨rfl, ⟨hchain.1, hchain.2 b⟩⟩)

end KoanRef.Machine
