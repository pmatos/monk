import KoanTest.TailDialect
import KoanRef.MachineBound

/-!
The chain under `@outer` on `koan-toy`'s tail-call dialect (#222): `@countf`
calls only by tail calls and tail-calls itself, so the chain it starts with
`@outer`'s call waiting, and `@outer` itself below it, is the one function. The bound across the run of
`@outer` is a theorem, in place of the `#guard` that counted 100 choices.
-/

namespace KoanTest.Tail

open Koan Memory KoanRef

/-- The functions of the chain under `@outer`: `@countf` alone, which
tail-calls itself. -/
def countfChain (f : Func TailDialect) : Prop := f = countf

/-- Enumerate the ops of the three blocks of `@countf`, for the proofs of
the chain's closure. -/
theorem countf_blocks :
    countf.blocks =
      [⟨"entry", [], [brz]⟩,
       ⟨"done", [], [mk [] (.ret 8) ["x"]]⟩,
       ⟨"rec", [], [mk [("c", int 1)] .flip [], mk [("y", int 8)] (.dec 8) ["x"],
         mk [] (.tcall 8 "countf") ["y"]]⟩] := rfl

theorem countfChain_noCall : ∀ f, countfChain f → Machine.Func.TailCallsOnly f := by
  intro f hf b hb o ho hT
  subst hf
  rw [countf_blocks] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · simp only [List.mem_singleton] at ho
    subst ho
    simp [brz, mk, isTerminator] at hT
  · simp only [List.mem_singleton] at ho
    subst ho
    simp [mk, isTerminator] at hT
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl
    · rfl
    · rfl
    · simp [mk, isTerminator] at hT

/-- The chain under `@outer` is closed under named tail calls: `@countf`
tail-calls only itself. -/
theorem countfChain_fixed : ∀ f, countfChain f → ∀ b ∈ f.blocks, ∀ o ∈ b.body, ∀ s g,
    isTerminator o.op = true → callee? o.op = some (.fixed s) →
      tailModule.func? s = some g → countfChain g := by
  intro f hf b hb o ho s g hT hcal hg
  subst hf
  have hb' := hb
  rw [countf_blocks] at hb'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
  rcases hb' with rfl | rfl | rfl
  · simp only [List.mem_singleton] at ho
    subst ho
    simp [brz, mk, callee?] at hcal
  · simp only [List.mem_singleton] at ho
    subst ho
    simp [mk, callee?] at hcal
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl
    · simp [mk, callee?] at hcal
    · simp [mk, callee?] at hcal
    · have hfixed : Callee.fixed s = Callee.fixed "countf" := by
        have h : callee? (d := TailDialect) (Tail.Op.tcall 8 "countf") = some (.fixed s) := hcal
        rw [show callee? (d := TailDialect) (Tail.Op.tcall 8 "countf") = some (.fixed "countf")
          from rfl] at h
        exact Option.some.inj h.symm
      have hs : s = "countf" := by cases hfixed; rfl
      subst hs
      have hgc : g = countf := by
        rw [show tailModule.func? "countf" = some countf from rfl] at hg
        exact Option.some.inj hg |>.symm
      subst hgc
      rfl

/-- The dialect's pick rule returns only functions of the chain: `@countf`
picks no callee at all, so the obligation holds vacuously. -/
theorem countfChain_picks : Machine.PickClosed (ε := Empty) (N := Unit) (u := fun _ => 0)
    tailModule countfChain := by
  intro f hf b hb o ho args S hcal
  subst hf
  have hb' := hb
  rw [countf_blocks] at hb'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
  rcases hb' with rfl | rfl | rfl
  · simp only [List.mem_singleton] at ho
    subst ho
    simp [brz, mk, callee?] at hcal
  · simp only [List.mem_singleton] at ho
    subst ho
    simp [mk, callee?] at hcal
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl
    · simp [mk, callee?] at hcal
    · simp [mk, callee?] at hcal
    · simp [mk, callee?] at hcal

theorem countfChain_chain : Machine.Module.TailChain tailModule countfChain where
  noCall := countfChain_noCall
  fixed := countfChain_fixed

/-- The call of `@outer` and the return after it. -/
def outerCall : Operation TailDialect := mk [("r", int 8)] (.call 8 "countf") ["x"]

/-- The return of `@outer`, after its call. -/
def outerRet : Operation TailDialect := mk [] (.ret 8) ["r"]

theorem outer_blocks : outer.body.blocks = [⟨"entry", [], [outerCall, outerRet]⟩] := rfl

/-- A return with only the run's first function waiting ends the path. -/
theorem top_ret_leaf {R : Type} (fin : List (DVal TailDialect) → Nat →
    Memories Unit (fun _ => 0) → R) {w0 : Machine.Wait TailDialect} (h0 : w0.caller = none)
    {vs : List (DVal TailDialect)} {k : Nat} {S : Memories Unit (fun _ => 0)} :
    ∃ l, Machine.pauseWith (ε := Empty) (fun _ => false) tailModule fin
      (Machine.Cur.ret vs k S) [w0] = .stopped (.leaf l) := by
  rw [Machine.pauseWith, Machine.placeLeaves, leave_run, Machine.pauseWith]
  simp only [h0]
  rw [Machine.pauseWith]
  exact ⟨_, rfl⟩

/-- `@outer`'s continuation after its call returns at once: the machine
stops at the end of the path. -/
theorem outer_ret_leaf {R : Type} (fin : List (DVal TailDialect) → Nat →
    Memories Unit (fun _ => 0) → R) {w0 : Machine.Wait TailDialect} (h0 : w0.caller = none)
    {n : Nat} {env : Bindings TailDialect} {S : Memories Unit (fun _ => 0)} :
    ∃ l, Machine.pauseWith (ε := Empty) (fun _ => false) tailModule fin
      (Machine.Cur.ops n outer env [outerRet] S) [w0] = .stopped (.leaf l) := by
  cases n with
  | zero => exact ⟨.ok (.ok .fuelExhausted), by unfold Machine.pauseWith; rfl⟩
  | succ n =>
    rw [Machine.pauseWith]
    simp only [outerRet, mk, Operation.ownsCoreRegion, List.any_nil, Bool.false_eq_true, ite_false]
    split
    · exact ⟨.ok (.error _), rfl⟩
    · rename_i args env' ha
      simp only [isTerminator, callee?, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true,
        ite_false, ite_true, DialectDenote.exit, Op.exit, StateT.run_pure]
      change ∃ l, Machine.pauseWith _ _ _ (Machine.Cur.ex n outer env' _ args (.pure (Exit.ret, S))) [w0] = _
      rw [Machine.pauseWith]
      split
      · exact top_ret_leaf fin h0
      · exact ⟨_, rfl⟩

/-- A stop under `@outer`'s call keeps it: every choice goes on with the
same functions waiting, `w1` for the call and `w0` for `@outer` itself,
and a chain state. -/
def pauseKeepsOuter (w1 w0 : Machine.Wait TailDialect) {R : Type} :
    Machine.Pause TailDialect Empty (Memories Unit (fun _ => 0)) R (fun _ => false) → Prop
  | .stopped (.choose _ _ k) => ∀ b, (k b).2 = [w1, w0] ∧ (k b).1.ChainState (N := Unit) (u := fun _ => 0) (ε := Empty) tailModule countfChain
  | .stopped (.leaf _) => True
  | .external .. => True
  | .operation .. => True

/-- In the chain under `@outer`'s call, every choice stops with exactly
`@outer`'s call and `@outer` waiting: the chain never pushes, and its
return into the call runs `@outer`'s `ret`, which ends the path. -/
theorem pauseWith_keepsOuter {w1 w0 : Machine.Wait TailDialect} {fr : Machine.Frame TailDialect}
    {R : Type} (fin : List (DVal TailDialect) → Nat → Memories Unit (fun _ => 0) → R)
    (h1 : w1.caller = some fr) (hf : fr.f = outer) (hos : fr.os = [outerRet])
    (h0 : w0.caller = none) (c : Machine.Cur TailDialect Empty (Memories Unit (fun _ => 0)))
    (stack : List (Machine.Wait TailDialect)) (hstack : stack = [w1, w0])
    (hc : c.ChainState (N := Unit) (u := fun _ => 0) (ε := Empty) tailModule countfChain) :
    pauseKeepsOuter w1 w0 (Machine.pauseWith (fun _ => false) tailModule fin c stack) := by
  have hpick := countfChain_picks
  have hM := countfChain_chain
  fun_induction Machine.pauseWith (fun _ => false) tailModule fin c stack
  case case6 n f env o os S st h args env' ha hT hos' hcal ih =>
    exact ih hstack hc.1
  case case7 n f env o os S st h args env' ha hT hos' s hcal ih =>
    refine ih hstack ⟨hc.1, ?_⟩
    intro g hg
    exact hc.2.2.1 o (List.mem_cons_self ..) s g hT hcal hg
  case case8 n f env o os S st h args env' ha hT hos' hcal ih =>
    refine ih hstack ⟨hc.1, ?_⟩
    exact hc.2.2.2 o (List.mem_cons_self ..) args S hcal
  case case10 n f env o os S st h args env' ha hT hnt hquiet ih =>
    refine ih hstack ⟨hc.1, ?_, ?_, ?_⟩
    · intro o' ho'
      exact hc.2.1 o' (List.mem_cons_of_mem o ho')
    · intro o' ho' s' g' hT' hcal' hg
      exact hc.2.2.1 o' (List.mem_cons_of_mem o ho') s' g' hT' hcal' hg
    · intro o' ho' args' S' hcal'
      exact hc.2.2.2 o' (List.mem_cons_of_mem o ho') args' S' hcal'
  case case11 n f env o os S st h args env' ha hT s hcal ih =>
    have hnone := hc.2.1 o (List.mem_cons_self ..) (Bool.of_not_eq_true hT)
    rw [hnone] at hcal
    cases hcal
  case case12 n f env o os S st h args env' ha hT hcal ih =>
    have hnone := hc.2.1 o (List.mem_cons_self ..) (Bool.of_not_eq_true hT)
    rw [hnone] at hcal
    cases hcal
  case case22 n f env o os st rs S env' hb ih => exact ih hstack hc
  case case26 => exact fun _ => ⟨hstack, hc⟩
  case case27 _ _ _ _ _ _ _ h ih => exact ih hstack trivial
  case case29 n f env o args st i S b env' hj ih =>
    refine ih hstack ⟨hc, ?_, ?_, ?_⟩
    · intro o' ho'
      exact hM.noCall f hc b (Machine.jump_mem hj) o' ho'
    · intro o' ho' s' g' hT hcal hg
      exact hM.fixed f hc b (Machine.jump_mem hj) o' ho' s' g' hT hcal hg
    · intro o' ho' args' S' hcal
      exact hpick f hc b (Machine.jump_mem hj) o' ho' args' S' hcal
  case case33 => exact fun _ => ⟨hstack, hc⟩
  case case35 vs k S w st ih =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hstack
    rw [Machine.placeLeaves, leave_run, Machine.pauseWith]
    simp only [h1]
    split
    · split
      · rw [hf, hos]
        obtain ⟨l, hl⟩ := outer_ret_leaf fin h0 (n := min k fr.n) (S := S.exit)
        rw [hl]
        exact trivial
      · exact trivial
    · exact trivial
  case case38 n f s ts cargs S st g hg hr body genv he ih =>
    obtain ⟨b, hb, rfl⟩ := Machine.enter_mem he
    refine ih hstack ⟨hc.2 g hg, ?_, ?_, ?_⟩
    · intro o' ho'
      exact hM.noCall g (hc.2 g hg) b hb o' ho'
    · intro o' ho' s' g' hT hcal hg'
      exact hM.fixed g (hc.2 g hg) b hb o' ho' s' g' hT hcal hg'
    · intro o' ho' args' S' hcal
      exact hpick g (hc.2 g hg) b hb o' ho' args' S' hcal
  case case41 f ts cargs st s S ih =>
    refine ih hstack ⟨hc.1, ?_⟩
    simpa [Machine.ChoiceTree.Picks, Machine.ChoiceTree.All] using hc.2
  case case44 => exact fun b => ⟨hstack, hc.1, hc.2 b⟩
  case case49 ih => exact ih hstack hc
  case case52 => exact fun _ => ⟨hstack, hc⟩
  all_goals first
    | exact trivial
    | exact False.elim (show False from hc)

/-- A state of the chain under `@outer`'s call: the call and `@outer` wait
for `@countf`, and the machine runs a chain state. -/
def OuterChain (q : Machine.Cur TailDialect Empty (Memories Unit (fun _ => 0)) ×
    List (Machine.Wait TailDialect)) : Prop :=
  ∃ w1 w0 fr, q.2 = [w1, w0] ∧ w1.caller = some fr ∧ fr.f = outer ∧ fr.os = [outerRet] ∧
    w0.caller = none ∧ q.1.ChainState (N := Unit) (u := fun _ => 0) (ε := Empty) tailModule countfChain

/-- A stop under `@outer`'s call that is a choice goes on with the same
functions waiting and a chain state. -/
theorem pauseKeepsOuter.advance {w1 w0 : Machine.Wait TailDialect} {R : Type}
    {p : Machine.Pause TailDialect Empty (Memories Unit (fun _ => 0)) R (fun _ => false)}
    (hk : pauseKeepsOuter w1 w0 p) {w : Nat} {kd : ChoiceKind}
    {k : BitVec w → Machine.Cur TailDialect Empty (Memories Unit (fun _ => 0)) ×
      List (Machine.Wait TailDialect)}
    (hadv : p.withoutWorld = .choose w kd k) :
    ∀ b, (k b).2 = [w1, w0] ∧ (k b).1.ChainState (N := Unit) (u := fun _ => 0) (ε := Empty)
      tailModule countfChain := by
  cases p with
  | stopped stop =>
    cases stop with
    | leaf => cases hadv
    | choose w' kd' k' => cases hadv; exact hk
  | external => cases hadv
  | operation n f env o os args state stack hsel => simp at hsel

/-- The chain's state is closed under the machine's steps: a choice from a
chain state under `@outer`'s call keeps that call and `@outer` waiting. -/
theorem OuterChain.step {q : Machine.Cur TailDialect Empty (Memories Unit (fun _ => 0)) ×
    List (Machine.Wait TailDialect)} (hq : OuterChain q) {w : Nat} {kd : ChoiceKind}
    {k : BitVec w → Machine.Cur TailDialect Empty (Memories Unit (fun _ => 0)) ×
      List (Machine.Wait TailDialect)}
    (hadv : Machine.advance tailModule (fun vs _ => vs) q.1 q.2 = .choose w kd k) :
    ∀ b, OuterChain (k b) := by
  obtain ⟨w1, w0, fr, hst, h1, hf, hos, h0, hc⟩ := hq
  have hk := pauseWith_keepsOuter (fun vs _ _ => vs) h1 hf hos h0 q.1 q.2 hst hc
  have := pauseKeepsOuter.advance hk hadv
  intro b
  obtain ⟨hst', hc'⟩ := this b
  exact ⟨w1, w0, fr, hst', h1, hf, hos, h0, hc'⟩

/-- The body of `@outer` that a run enters is its one block. -/
theorem outer_body {x : BitVec 8} {body : List (Operation TailDialect)} {env : Env TailDialect}
    (hen : outer.enter [⟨int 8, (.value x : toType (int 8))⟩] = .ok (body, env)) :
    body = [outerCall, outerRet] := by
  obtain ⟨e, he, -, -, hp⟩ := Func.enter_eq_ok hen
  have hentry : outer.blocks.head? = some ⟨"entry", [], [outerCall, outerRet]⟩ := rfl
  rw [hentry] at he
  cases he
  exact (Prod.mk.inj hp).1

/-- The state that a run of `@outer` on `%x = x` starts from. -/
abbrev outerStart (x : BitVec 8) (fuel : Nat) (body : List (Operation TailDialect)) :
    Machine.Cur TailDialect Empty (Memories Unit (fun _ => 0)) :=
  .slot none fuel outer body [⟨int 8, (.value x : toType (int 8))⟩]
    ((resultSlots (m := StateT (Memories Unit (fun _ => 0)) (ChoiceTree Empty)) outer.resultAttrsAll
      outer.results).run Memories.empty)

/-- The pause that starts `@outer`: every choice it stops at runs the chain
under `@outer`'s call. -/
theorem outer_start_step {x : BitVec 8} {body : List (Operation TailDialect)}
    {env : Env TailDialect}
    (hen : outer.enter [⟨int 8, (.value x : toType (int 8))⟩] = .ok (body, env)) (fuel : Nat)
    {w : Nat} {kd : ChoiceKind}
    {k : BitVec w → Machine.Cur TailDialect Empty (Memories Unit (fun _ => 0)) ×
      List (Machine.Wait TailDialect)}
    (hadv : Machine.advance tailModule (fun vs _ => vs) (outerStart x fuel body) [] = .choose w kd k) :
    ∀ b, OuterChain (k b) := by
  have hbody := outer_body hen
  obtain ⟨os0, hos0⟩ := slots_run outer.resultAttrsAll outer.results Memories.empty
  unfold Machine.advance Machine.pause outerStart at hadv
  rw [hos0, Machine.pauseWith_slot, args_run, Machine.pauseWith_arg, hbody] at hadv
  cases fuel with
  | zero =>
    rw [Machine.pauseWith] at hadv
    cases hadv
  | succ n =>
    rw [Machine.pauseWith] at hadv
    simp only [outerCall, mk, Operation.ownsCoreRegion, List.any_nil, Bool.false_eq_true,
      ite_false] at hadv
    split at hadv
    · cases hadv
    · rename_i args genv' ha
      simp [isTerminator, callee?] at hadv
      cases he : Bindings.enter countf args with
      | error e =>
        rw [Machine.pauseWith] at hadv
        simp only [show tailModule.func? "countf" = some countf from rfl, he] at hadv
        cases hadv
      | ok p =>
        obtain ⟨bodyc, genv⟩ := p
        obtain ⟨os1, hos1⟩ := slots_run countf.resultAttrsAll countf.results
          (Memories.empty.enter : Memories Unit (fun _ => 0))
        rw [Machine.pauseWith_call rfl he, hos1, Machine.pauseWith_slot, args_run,
          Machine.pauseWith_arg] at hadv
        obtain ⟨bb, hbb, hbodyc⟩ := Machine.enter_mem he
        have hcs : (Machine.Cur.ops n countf (Bindings.ofEnv (countf.bindParams args.toDVals)) bodyc
            (Memories.empty.enter.enter : Memories Unit (fun _ => 0))).ChainState
            (N := Unit) (u := fun _ => 0) (ε := Empty) tailModule countfChain := by
          refine ⟨rfl, ?_, ?_, ?_⟩
          · intro o' ho'
            rw [← hbodyc] at ho'
            exact countfChain_chain.noCall countf rfl bb hbb o' ho'
          · intro o' ho' s' g' hT hcal hg
            rw [← hbodyc] at ho'
            exact countfChain_chain.fixed countf rfl bb hbb o' ho' s' g' hT hcal hg
          · intro o' ho' args' S' hcal
            rw [← hbodyc] at ho'
            exact countfChain_picks countf rfl bb hbb o' ho' args' S' hcal
        have hk := pauseWith_keepsOuter (R := List (DVal TailDialect)) (fun vs _ _ => vs)
          (w1 := ⟨some ⟨n, outer, genv', outerCall, [outerRet], "countf"⟩, countf.resultAttrsAll, os1⟩)
          (w0 := ⟨none, outer.resultAttrsAll, os0⟩) rfl rfl rfl rfl _ _ rfl hcs
        intro b
        obtain ⟨hst, hc⟩ := pauseKeepsOuter.advance hk hadv b
        exact ⟨_, _, _, hst, rfl, rfl, rfl, rfl, hc⟩

/-- Every state that the machine reaches from the start of `@outer` is the
start itself, or a chain state under `@outer`'s call. -/
theorem outer_reach {x : BitVec 8} {body : List (Operation TailDialect)}
    {env : Env TailDialect}
    (hen : outer.enter [⟨int 8, (.value x : toType (int 8))⟩] = .ok (body, env)) (fuel : Nat)
    {q : Machine.Cur TailDialect Empty (Memories Unit (fun _ => 0)) ×
      List (Machine.Wait TailDialect)}
    (h : Machine.Reaches (ε := Empty) tailModule (fun vs _ => vs) (outerStart x fuel body, []) q) :
    (q.1 = outerStart x fuel body ∧ q.2 = ([] : List (Machine.Wait TailDialect))) ∨ OuterChain q := by
  induction h with
  | refl => exact Or.inl ⟨rfl, rfl⟩
  | choose b _ hadv ih =>
    rcases ih with hq | hc
    · obtain ⟨hq1, hq2⟩ := hq
      rw [hq1, hq2] at hadv
      exact Or.inr (outer_start_step hen fuel hadv b)
    · exact Or.inr (OuterChain.step hc hadv b)

/-- The space promise across the run of `@outer`: under its one call, the
chain of tail calls of `@countf` keeps at most that call and `@outer`
itself waiting, and one caller, at every choice, whatever the fuel and
whatever it chooses. -/
theorem outer_waiting_le {x : BitVec 8} {body : List (Operation TailDialect)}
    {env : Env TailDialect}
    (hen : outer.enter [⟨int 8, (.value x : toType (int 8))⟩] = .ok (body, env)) (fuel : Nat)
    {q : Machine.Cur TailDialect Empty (Memories Unit (fun _ => 0)) ×
      List (Machine.Wait TailDialect)}
    (h : Machine.Reaches (ε := Empty) tailModule (fun vs _ => vs) (outerStart x fuel body, []) q) :
    q.2.length ≤ 2 ∧ (q.2.filter (·.caller.isSome)).length ≤ 1 := by
  rcases outer_reach hen fuel h with ⟨-, hq2⟩ | ⟨w1, w0, fr, hst, h1, -, -, h0, -⟩
  · rw [hq2]
    simp
  · rw [hst]
    simp [h1, h0]


/-- The bound's chain hypothesis is load-bearing: `@deepf` calls itself with
an ordinary call, so it is not a function of a chain of tail calls, and its
run pushes a caller at each level (`waitingOf deepf 100 = List.range 100`, in
`KoanTest.TailMachine`). The same run from the empty stack reaches a choice
with one caller waiting, which the bound forbids were the hypothesis
dropped. -/
theorem deepf_not_tailCallsOnly : ¬ Machine.Func.TailCallsOnly deepf := by
  unfold Machine.Func.TailCallsOnly
  decide

end KoanTest.Tail
