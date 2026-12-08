import KoanTest.TailDialect
import KoanRef.MachineBound

/-!
The chain under `@outer` on `koan-toy`'s tail-call dialect (#222): `@countf`
calls only by tail calls and tail-calls itself, so the chain it starts with
`@outer`'s frame waiting is the one function. The bound across the run of
`@outer` is a theorem, in place of the `#guard` that counted 100 choices.
-/

namespace KoanTest.Tail

open Koan Memory KoanRef

/-- The functions of the chain under `@outer`: `@countf` alone, which
tail-calls itself. -/
def countfChain (f : Func TailDialect) : Prop := f = countf

theorem countfChain_noCall : ∀ f, countfChain f → Machine.Func.TailCallsOnly f := by
  intro f hf b hb o ho hT
  subst hf
  have hblocks : countf.blocks =
      [⟨"entry", [], [brz]⟩,
       ⟨"done", [], [mk [] (.ret 8) ["x"]]⟩,
       ⟨"rec", [], [mk [("c", int 1)] .flip [], mk [("y", int 8)] (.dec 8) ["x"],
         mk [] (.tcall 8 "countf") ["y"]]⟩] := rfl
  rw [hblocks] at hb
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

/-- Enumerate the ops of the three blocks of `@countf`, for the proofs of
the chain's closure. -/
theorem countf_blocks :
    countf.blocks =
      [⟨"entry", [], [brz]⟩,
       ⟨"done", [], [mk [] (.ret 8) ["x"]]⟩,
       ⟨"rec", [], [mk [("c", int 1)] .flip [], mk [("y", int 8)] (.dec 8) ["x"],
         mk [] (.tcall 8 "countf") ["y"]]⟩] := rfl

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

/-- `@outer`'s continuation after its call returns at once: the machine
stops at the end of the path. -/
theorem outer_ret_leaf {R : Type} (fin : List (DVal TailDialect) → Nat →
    Memories Unit (fun _ => 0) → R) {n : Nat} {env : Bindings TailDialect}
    {S : Memories Unit (fun _ => 0)} :
    ∃ l, Machine.pauseWith (ε := Empty) (fun _ => false) tailModule fin
      (Machine.Cur.ops n outer env [outerRet] S) [] = .stopped (.leaf l) := by
  cases n with
  | zero => exact ⟨.ok (.ok .fuelExhausted), by unfold Machine.pauseWith; rfl⟩
  | succ n =>
    unfold Machine.pauseWith
    simp only [outerRet, mk, Operation.ownsCoreRegion, List.any_nil, Bool.false_eq_true, ite_false]
    split
    · exact ⟨.ok (.error _), rfl⟩
    · rename_i args env' ha
      simp only [DialectDenote.exit, Op.exit, StateT.run_pure]
      unfold Machine.pauseWith
      simp only [isTerminator, callee?]
      unfold Machine.pauseWith
      simp only [isTerminator, callee?, Bool.false_eq_true]
      exact ⟨.ok (.ok (.ret (fin args.toDVals n S.exit))), rfl⟩
/-- A stop under `@outer`'s frame keeps it: every choice goes on with the
same frame waiting and a chain state. -/
def pauseKeepsOuter (fr : Machine.Frame TailDialect) {R : Type} :
    Machine.Pause TailDialect Empty (Memories Unit (fun _ => 0)) R (fun _ => false) → Prop
  | .stopped (.choose _ _ k) => ∀ b, (k b).2 = [fr] ∧ (k b).1.ChainState (N := Unit) (u := fun _ => 0) (ε := Empty) tailModule countfChain
  | .stopped (.leaf _) => True
  | .external .. => True
  | .operation .. => True

/-- In the chain under `@outer`'s frame, every choice stops with exactly
that frame waiting: the chain never pushes a frame, and its return into the
frame runs `@outer`'s `ret`, which ends the path. -/
theorem pauseWith_keepsOuter {fr : Machine.Frame TailDialect} {R : Type}
    (fin : List (DVal TailDialect) → Nat → Memories Unit (fun _ => 0) → R)
    (hf : fr.f = outer)
    (hos : fr.os = [outerRet]) (c : Machine.Cur TailDialect Empty (Memories Unit (fun _ => 0)))
    (stack : List (Machine.Frame TailDialect)) (hstack : stack = [fr])
    (hc : c.ChainState (N := Unit) (u := fun _ => 0) (ε := Empty) tailModule countfChain) :
    pauseKeepsOuter fr (Machine.pauseWith (fun _ => false) tailModule fin c stack) := by
  have hpick := countfChain_picks
  have hM := countfChain_chain
  fun_induction Machine.pauseWith (fun _ => false) tailModule fin c stack
  case case1 => exact trivial
  case case2 => exact trivial
  case case3 => exact trivial
  case case4 => exact trivial
  case case5 => exact trivial
  case case6 n f env o os S st h args env' ha hT hos' hcal ih =>
    exact ih hstack hc.1
  case case7 n f env o os S st h args env' ha hT hos' s hcal ih =>
    refine ih hstack ⟨hc.1, ?_⟩
    intro g hg
    exact hc.2.2.1 o (List.mem_cons_self ..) s g hT hcal hg
  case case8 n f env o os S st h args env' ha hT hos' hcal ih =>
    refine ih hstack ⟨hc.1, ?_⟩
    exact hc.2.2.2 o (List.mem_cons_self ..) args S hcal
  case case9 => exact trivial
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
  case case13 => exact trivial
  case case14 => exact trivial
  case case15 => exact trivial
  case case16 => exact False.elim (show False from hc)
  case case17 => exact trivial
  case case18 => exact False.elim (show False from hc)
  case case19 => exact False.elim (show False from hc)
  case case20 => exact False.elim (show False from hc)
  case case21 => exact False.elim (show False from hc)
  case case22 n f env o os st rs S env' hb ih => exact ih hstack hc
  case case23 => exact trivial
  case case24 => exact trivial
  case case25 => exact trivial
  case case26 => exact fun _ => ⟨hstack, hc⟩
  case case27 _ _ _ _ _ _ _ h ih => exact ih hstack trivial
  case case28 => exact trivial
  case case29 n f env o args st i S b env' hj ih =>
    refine ih hstack ⟨hc, ?_, ?_, ?_⟩
    · intro o' ho'
      exact hM.noCall f hc b (Machine.jump_mem hj) o' ho'
    · intro o' ho' s' g' hT hcal hg
      exact hM.fixed f hc b (Machine.jump_mem hj) o' ho' s' g' hT hcal hg
    · intro o' ho' args' S' hcal
      exact hpick f hc b (Machine.jump_mem hj) o' ho' args' S' hcal
  case case30 => exact trivial
  case case31 => exact trivial
  case case32 => exact trivial
  case case33 => exact fun _ => ⟨hstack, hc⟩
  case case34 => exact trivial
  case case35 vs k S fr' st h env' hb ih =>
    have hcons : fr' :: st = [fr] := hstack
    have hfr : fr' = fr := (List.cons.inj hcons).1
    have hst : st = [] := (List.cons.inj hcons).2
    rw [hfr, hst, hf, hos]
    obtain ⟨l, hl⟩ := outer_ret_leaf fin (n := min k fr.n) (env := env') (S := S.exit)
    rw [hl]
    exact trivial
  case case36 => exact trivial
  case case37 => exact trivial
  case case38 => exact trivial
  case case39 => exact trivial
  case case40 n f s ts cargs S st g hg hr body genv he ih =>
    obtain ⟨b, hb, rfl⟩ := Machine.enter_mem he
    refine ih hstack ⟨hc.2 g hg, ?_, ?_, ?_⟩
    · intro o' ho'
      exact hM.noCall g (hc.2 g hg) b hb o' ho'
    · intro o' ho' s' g' hT hcal hg'
      exact hM.fixed g (hc.2 g hg) b hb o' ho' s' g' hT hcal hg'
    · intro o' ho' args' S' hcal
      exact hpick g (hc.2 g hg) b hb o' ho' args' S' hcal
  case case41 => exact trivial
  case case42 => exact trivial
  case case43 f ts cargs st s S ih =>
    refine ih hstack ⟨hc.1, ?_⟩
    simpa [Machine.ChoiceTree.Picks, Machine.ChoiceTree.All] using hc.2
  case case44 => exact trivial
  case case45 => exact trivial
  case case46 => exact fun b => ⟨hstack, hc.1, hc.2 b⟩

/-- A state of the chain under `@outer`'s frame: the frame waits for
`@countf`, and the machine runs a chain state. -/
def OuterChain (q : Machine.Cur TailDialect Empty (Memories Unit (fun _ => 0)) ×
    List (Machine.Frame TailDialect)) : Prop :=
  ∃ fr, q.2 = [fr] ∧ fr.f = outer ∧ fr.os = [outerRet] ∧
    q.1.ChainState (N := Unit) (u := fun _ => 0) (ε := Empty) tailModule countfChain

/-- A stop under `@outer`'s frame that is a choice goes on with that frame
waiting and a chain state. -/
theorem pauseKeepsOuter.advance {fr : Machine.Frame TailDialect} {R : Type}
    {p : Machine.Pause TailDialect Empty (Memories Unit (fun _ => 0)) R (fun _ => false)}
    (hk : pauseKeepsOuter fr p) {w : Nat} {kd : ChoiceKind}
    {k : BitVec w → Machine.Cur TailDialect Empty (Memories Unit (fun _ => 0)) ×
      List (Machine.Frame TailDialect)}
    (hadv : p.withoutWorld = .choose w kd k) :
    ∀ b, (k b).2 = [fr] ∧ (k b).1.ChainState (N := Unit) (u := fun _ => 0) (ε := Empty)
      tailModule countfChain := by
  cases p with
  | stopped stop =>
    cases stop with
    | leaf => cases hadv
    | choose w' kd' k' => cases hadv; exact hk
  | external => cases hadv
  | operation n f env o os args state stack hsel => simp at hsel

/-- The chain's state is closed under the machine's steps: a choice from a
chain state under `@outer`'s frame keeps that frame. -/
theorem OuterChain.step {q : Machine.Cur TailDialect Empty (Memories Unit (fun _ => 0)) ×
    List (Machine.Frame TailDialect)} (hq : OuterChain q) {w : Nat} {kd : ChoiceKind}
    {k : BitVec w → Machine.Cur TailDialect Empty (Memories Unit (fun _ => 0)) ×
      List (Machine.Frame TailDialect)}
    (hadv : Machine.advance tailModule (fun vs _ => vs) q.1 q.2 = .choose w kd k) :
    ∀ b, OuterChain (k b) := by
  obtain ⟨fr, hst, hf, hos, hc⟩ := hq
  have hk := pauseWith_keepsOuter (fun vs _ _ => vs) hf hos q.1 q.2 hst hc
  have := pauseKeepsOuter.advance hk hadv
  intro b
  obtain ⟨hst', hc'⟩ := this b
  exact ⟨fr, hst', hf, hos, hc'⟩

/-- The body of `@outer` that a run enters is its one block. -/
theorem outer_body {x : BitVec 8} {body : List (Operation TailDialect)} {env : Env TailDialect}
    (hen : outer.enter [⟨int 8, (.value x : toType (int 8))⟩] = .ok (body, env)) :
    body = [outerCall, outerRet] := by
  obtain ⟨e, he, -, -, hp⟩ := Func.enter_eq_ok hen
  have hentry : outer.blocks.head? = some ⟨"entry", [], [outerCall, outerRet]⟩ := rfl
  rw [hentry] at he
  cases he
  exact (Prod.mk.inj hp).1

/-- The pause that starts `@outer`: every choice it stops at runs the chain
under the frame of `@outer`'s call. -/
theorem outer_start_step {x : BitVec 8} {body : List (Operation TailDialect)}
    {env : Env TailDialect}
    (hen : outer.enter [⟨int 8, (.value x : toType (int 8))⟩] = .ok (body, env)) (fuel : Nat)
    {w : Nat} {kd : ChoiceKind}
    {k : BitVec w → Machine.Cur TailDialect Empty (Memories Unit (fun _ => 0)) ×
      List (Machine.Frame TailDialect)}
    (hadv : Machine.advance tailModule (fun vs _ => vs)
      (Machine.Cur.ops fuel outer (Bindings.ofEnv env) body Memories.empty.enter) [] = .choose w kd k) :
    ∀ b, OuterChain (k b) := by
  have hbody := outer_body hen
  cases fuel with
  | zero =>
    unfold Machine.advance Machine.pause Machine.pauseWith at hadv
    cases hadv
  | succ n =>
    rw [hbody] at hadv
    unfold Machine.advance Machine.pause Machine.pauseWith at hadv
    simp only [outerCall, mk, Operation.ownsCoreRegion, List.any_nil, Bool.false_eq_true,
      ite_false] at hadv
    split at hadv
    · cases hadv
    · rename_i args genv' ha
      simp [isTerminator, callee?] at hadv
      unfold Machine.pauseWith at hadv
      split at hadv
      · cases hadv
      · rename_i g hg
        rw [show tailModule.func? "countf" = some countf from rfl] at hg
        cases hg
        split at hadv
        · cases hadv
        · rename_i bodyc genv he
          obtain ⟨bb, hbb, hbodyc⟩ := Machine.enter_mem he
          have hcs : (Machine.Cur.ops n countf genv bodyc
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
            (fr := ⟨n, outer, genv', outerCall, [outerRet], "countf"⟩) rfl rfl _ [_] rfl hcs
          intro b
          obtain ⟨hst, hc⟩ := pauseKeepsOuter.advance hk hadv b
          exact ⟨_, hst, rfl, rfl, hc⟩

/-- Every state that the machine reaches from the start of `@outer` is the
start itself, or a chain state under the frame of its call. -/
theorem outer_reach {x : BitVec 8} {body : List (Operation TailDialect)}
    {env : Env TailDialect}
    (hen : outer.enter [⟨int 8, (.value x : toType (int 8))⟩] = .ok (body, env)) (fuel : Nat)
    {q : Machine.Cur TailDialect Empty (Memories Unit (fun _ => 0)) ×
      List (Machine.Frame TailDialect)}
    (h : Machine.Reaches (ε := Empty) tailModule (fun vs _ => vs)
      (Machine.Cur.ops fuel outer (Bindings.ofEnv env) body Memories.empty.enter, []) q) :
    (q.1 = Machine.Cur.ops fuel outer (Bindings.ofEnv env) body Memories.empty.enter ∧
      q.2 = ([] : List (Machine.Frame TailDialect))) ∨ OuterChain q := by
  induction h with
  | refl => exact Or.inl ⟨rfl, rfl⟩
  | choose b _ hadv ih =>
    rcases ih with hq | hc
    · obtain ⟨hq1, hq2⟩ := hq
      rw [hq1, hq2] at hadv
      exact Or.inr (outer_start_step hen fuel hadv b)
    · exact Or.inr (OuterChain.step hc hadv b)

/-- The space promise across the run of `@outer`: under its one call, the
chain of tail calls of `@countf` keeps at most that one frame waiting, at
every choice, whatever the fuel and whatever it chooses. -/
theorem outer_waiting_le {x : BitVec 8} {body : List (Operation TailDialect)}
    {env : Env TailDialect}
    (hen : outer.enter [⟨int 8, (.value x : toType (int 8))⟩] = .ok (body, env)) (fuel : Nat)
    {q : Machine.Cur TailDialect Empty (Memories Unit (fun _ => 0)) ×
      List (Machine.Frame TailDialect)}
    (h : Machine.Reaches (ε := Empty) tailModule (fun vs _ => vs)
      (Machine.Cur.ops fuel outer (Bindings.ofEnv env) body Memories.empty.enter, []) q) :
    q.2.length ≤ 1 := by
  rcases outer_reach hen fuel h with ⟨-, hq2⟩ | ⟨fr, hst, -, -, -⟩
  · rw [hq2]
    simp
  · rw [hst]
    simp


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
