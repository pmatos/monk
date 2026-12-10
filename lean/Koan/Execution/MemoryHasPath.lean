import Koan.Execution.MemoryProgress

/-!
# Progress with memory

A run with memory of a function has an outcome at every budget, when every
function of its module is valid and runs within the module with memory,
each op that runs by its own rule, and the rule of each op whose callee is
picked (#48), has an outcome from the memories it starts from, which a
dialect lawful in its totality gives at every naming. The proof is the one
for no stuck path (`Koan.Execution.MemoryProgress`), read for a path: by
induction on the budget, from any op of any block on, from any memories,
calls and tail calls included.
-/

namespace Koan

open SetM Memory

section

variable {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem]
  {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d (StateT (Memories Mem unit) SetM)]
  [DialectValidation d] {ctx : ModuleContext d} {M : Module d}

/-- A tail call of a function that `M` can tail-call, with `n` steps for
the callee, from any memories, has a path, when no run with memory of a
function of `M` with at most `n` steps, from the entry of its body,
lacks a path from any memories, and the hooks have an outcome from any
memories. -/
theorem Module.memTail_hasPath (hv : ∀ g ∈ M.funcs, g.Valid ctx)
    (hk : HooksHaveOutcome (Memories Mem unit) d) {N : Nat}
    (ih : ∀ m < N + 1, ∀ f ∈ M.funcs, ∀ b ∈ f.blocks, ∀ (i : Nat) (env : Env d),
      i < b.body.length → env.Scoped f b.label i → ∀ S : Memories Mem unit,
        HasPath (fromState (Func.runOps (m := StateT (Memories Mem unit) SetM) M m f env
          (b.body.drop i)) S))
    {ts rs : List d.Ty} {s : Name} (hok : M.tailTyped ts rs s = true)
    {us : List d.Ty} (args : HVector toType us) (hty : args.toDVals.map (·.1) = ts) {n : Nat}
    (hn : n ≤ N) (S : Memories Mem unit) :
    HasPath (fromState (match M.func? s with
      | some g =>
        if g.results = rs then do
          let (body, _) ← liftExcept (g.enter args.toDVals)
          Func.tailBody (fun g env os => Func.runOps M n g env os) g args.toDVals body
        else liftExcept (stuck s!"@{s} returns values of types other than its caller's result types")
      | none => liftExcept (stuck s!"@{s} is not a function of the module, which a tail call needs") :
        ExceptT Stuck (StateT (Memories Mem unit) SetM) (Result (List (DVal d) × Nat))) S) := by
  unfold Module.tailTyped at hok
  split at hok
  · rename_i g hg
    try simp only [hg]
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨hgp, hgr⟩ := hok
    rw [ite_eq_left hgr]
    have hgm : g ∈ M.funcs := List.mem_of_find?_eq_some hg
    have hvg := hv g hgm
    obtain ⟨e, he, hep⟩ := hvg.entry
    have hem : e ∈ g.blocks := List.mem_of_mem_head? he
    have hty' : args.toDVals.map (·.1) = g.params.map (·.2) := hty.trans hgp.symm
    simp only [Func.enter_ok he hep hty', liftExcept_ok_bind]
    exact HasPath.fromState_tailBody hk (fun args' S ha => by
      have h := ih n (by omega) g hgm e hem 0 _ (List.length_pos_iff.2 (hvg.blocksNonEmpty e hem))
        (Env.scoped_params hvg he hep (ha.trans hty')) S
      rwa [List.drop_zero] at h) S
  · cases hok

/-- A run with memory of a function of the module `M` has a path, from any
op of any of its blocks on, with an environment that holds the values in
scope there, from any memories, when every function of `M` is valid and
runs within `M` with memory, every op of `M` that runs by its own rule
has an outcome from any memories, and so has the rule of every op of `M`
whose callee is picked. -/
theorem Module.calls_memHasPath (hv : ∀ g ∈ M.funcs, g.Valid ctx)
    (hm : ∀ g ∈ M.funcs, g.MemInModule unit M)
    (ht : ∀ g ∈ M.funcs, ∀ b ∈ g.blocks, ∀ o ∈ b.body,
      callee? o.op = none →
        OpHasOutcome (σ := Memories Mem unit) o.op)
    (hpt : ∀ g ∈ M.funcs, ∀ b ∈ g.blocks, ∀ o ∈ b.body, callee? o.op = some .picked →
      ∀ ok args, HasOutcome (DialectDenote.pick (m := StateT (Memories Mem unit) SetM) o.op ok args))
    (hk : HooksHaveOutcome (Memories Mem unit) d) (n : Nat) :
    ∀ f ∈ M.funcs, ∀ b ∈ f.blocks, ∀ (i : Nat) (env : Env d), i < b.body.length →
      env.Scoped f b.label i → ∀ S : Memories Mem unit,
        HasPath (fromState (Func.runOps (m := StateT (Memories Mem unit) SetM) M n f env
          (b.body.drop i)) S) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro f hf b hb i env hi hold S
    cases n with
    | zero => simp only [Func.runOps, fromState_pure]; exact HasPath.pure'
    | succ n =>
    have hvf := hv f hf
    have ho := List.getElem_mem hi
    obtain ⟨hreg, ⟨args, hargs⟩, hrty, hlast, hnext⟩ := Func.op_ready_of_scoped hvf hb hi hold
    rw [List.drop_eq_getElem_cons hi]
    simp only [Func.runOps]
    rw [ite_eq_right (by simp [hreg]), hargs, liftExcept_ok_bind]
    split
    · rename_i hT
      rw [ite_eq_right (by simp [hlast hT])]
      split
      · rename_i hc
        refine HasPath.fromState_bind
          (HasPath.fromState_lift ((ht f hf b hb _ ho hc args).2 hT S)) fun x S' hx => ?_
        have hex := fromState_lift_ok hx
        cases x with
        | ret =>
          rw [ite_eq_left ((hm f hf).returns b hb _ ho hT args _ _ hex), fromState_pure]
          exact HasPath.pure'
        | goto k =>
          obtain ⟨hk, hres⟩ := (hm f hf).jumps b hb _ ho hT args _ k _ hex
          obtain ⟨tgt, env', hj, htm, hold'⟩ := Func.jump_ok hvf hb hi hold hT hres hk
          dsimp only
          rw [hj, liftExcept_ok_bind]
          have hhp := ih n (by omega) f hf tgt htm 0 env'
            (List.length_pos_iff.2 (hvf.blocksNonEmpty tgt htm)) hold' S'
          rwa [List.drop_zero] at hhp
      · rename_i s heq
        exact Module.memTail_hasPath hv hk ih ((hm f hf).tails b hb _ ho hT s heq) args
          (HVector.toDVals_types args) (Nat.le_refl n) S
      · rename_i heq
        refine HasPath.fromState_bind (HasPath.fromState_lift (hpt f hf b hb _ ho heq _ args S))
          fun s S₁ hs => ?_
        cases n with
        | zero => rw [fromState_pure]; exact HasPath.pure'
        | succ n =>
        exact Module.memTail_hasPath hv hk ih
          (Module.tailTyped_of_tailCallable ((hm f hf).tailPicks b hb _ ho hT heq args S s S₁ (fromState_lift_ok hs))) args.tail
          (HVector.toDVals_types _) (Nat.le_succ n) S₁
    · rename_i hT
      have hTf : isTerminator b.body[i].op = false := by simpa using hT
      split
      · rename_i hc
        refine HasPath.fromState_bind
          (HasPath.fromState_lift ((ht f hf b hb _ ho hc args).1 hTf S)) fun rs S' _ => ?_
        have hlen : (b.body[i].results.map (·.1)).length = rs.toDVals.length := by
          have h1 := congrArg List.length (HVector.toDVals_types rs)
          have h2 := congrArg List.length hrty
          simp only [List.length_map] at h1 h2 ⊢
          omega
        rw [Env.bind_ok _ _ hlen, liftExcept_ok_bind]
        exact ih n (by omega) f hf b hb (i + 1) _ (hnext hTf)
          (Func.scoped_next hvf hb hi hold rs hrty) S'
      · rename_i s heq
        have hok := (hm f hf).calls b hb _ ho hTf s heq
        unfold Module.callable at hok
        split at hok
        · rename_i g hg
          try simp only [hg]
          simp only [Bool.and_eq_true, beq_iff_eq] at hok
          obtain ⟨hgp, hgr⟩ := hok
          have hgm : g ∈ M.funcs := List.mem_of_find?_eq_some hg
          have hvg := hv g hgm
          obtain ⟨e, he, hep⟩ := hvg.entry
          have hem : e ∈ g.blocks := List.mem_of_mem_head? he
          have hty : args.toDVals.map (·.1) = g.params.map (·.2) :=
            (HVector.toDVals_types args).trans hgp.symm
          simp only [Func.callWith_ok (Func.enter_ok he hep hty)]
          have hhp : ∀ (args' : List (DVal d)) (S : Memories Mem unit),
              args'.map (·.1) = args.toDVals.map (·.1) →
              HasPath (fromState (Func.runOps (m := StateT (Memories Mem unit) SetM) M n g
                (g.bindParams args') e.body) S) := fun args' S ha => by
            have := ih n (by omega) g hgm e hem 0 _
              (List.length_pos_iff.2 (hvg.blocksNonEmpty e hem))
              (Env.scoped_params hvg he hep (ha.trans hty)) S
            simpa only [List.drop_zero] using this
          refine HasPath.fromState_bind (HasPath.fromState_callBody hk hhp _) fun r S' hr => ?_
          match r, hr with
          | .fuelExhausted, _ => rw [fromState_pure]; exact HasPath.pure'
          | .ret (vs, k), hr =>
            have hvs : vs.map (·.1) = returnTypes b.body[i].op :=
              ((MemReturnsTypes.callBody fun _ => Func.runOps_memReturns M n g _ _)
                S vs k S' hr).trans hgr
            have hlen : (b.body[i].results.map (·.1)).length = vs.length := by
              have h1 := congrArg List.length hvs
              have h2 := congrArg List.length hrty
              simp only [List.length_map] at h1 h2 ⊢
              omega
            simp only [hvs, ite_true, Env.bind_ok _ _ hlen, liftExcept_ok_bind]
            exact ih (min k n) (Nat.lt_succ_of_le (Nat.min_le_right _ _)) f hf b hb (i + 1) _
              (hnext hTf) (Func.scoped_results hvf hb hi hold (hvs.trans hrty.symm)) S'
        · rename_i hg
          try simp only [hg]
          simp only [hok, ↓reduceIte]
          refine HasPath.fromState_bind
            (HasPath.fromState_lift ⟨_, (extCall_stateT_setM _ _ _ _ _).2 rfl⟩) fun _ _ hvs => ?_
          cases (extCall_stateT_setM _ _ _ _ _).1 (fromState_lift_ok hvs)
      · rename_i heq
        refine HasPath.fromState_bind (HasPath.fromState_lift (hpt f hf b hb _ ho heq _ args S))
          fun s S₁ hs => ?_
        cases n with
        | zero => rw [fromState_pure]; exact HasPath.pure'
        | succ n =>
        dsimp only
        have hok := (hm f hf).picks b hb _ ho hTf heq args S s S₁ (fromState_lift_ok hs)
        unfold Module.callable at hok
        split at hok
        · rename_i g hg
          try simp only [hg]
          simp only [Bool.and_eq_true, beq_iff_eq] at hok
          obtain ⟨hgp, hgr⟩ := hok
          have hgm : g ∈ M.funcs := List.mem_of_find?_eq_some hg
          have hvg := hv g hgm
          obtain ⟨e, he, hep⟩ := hvg.entry
          have hem : e ∈ g.blocks := List.mem_of_mem_head? he
          have hty : args.tail.toDVals.map (·.1) = g.params.map (·.2) := by
            rw [HVector.toDVals_types]; exact hgp.symm
          simp only [Func.callWith_ok (Func.enter_ok he hep hty)]
          have hhp : ∀ (args' : List (DVal d)) (S : Memories Mem unit),
              args'.map (·.1) = args.tail.toDVals.map (·.1) →
              HasPath (fromState (Func.runOps (m := StateT (Memories Mem unit) SetM) M n g
                (g.bindParams args') e.body) S) := fun args' S ha => by
            have := ih n (by omega) g hgm e hem 0 _
              (List.length_pos_iff.2 (hvg.blocksNonEmpty e hem))
              (Env.scoped_params hvg he hep (ha.trans hty)) S
            simpa only [List.drop_zero] using this
          refine HasPath.fromState_bind (HasPath.fromState_callBody hk hhp _) fun r S' hr => ?_
          match r, hr with
          | .fuelExhausted, _ => rw [fromState_pure]; exact HasPath.pure'
          | .ret (vs, k), hr =>
            have hvs : vs.map (·.1) = returnTypes b.body[i].op :=
              ((MemReturnsTypes.callBody fun _ => Func.runOps_memReturns M n g _ _)
                S₁ vs k S' hr).trans hgr
            have hlen : (b.body[i].results.map (·.1)).length = vs.length := by
              have h1 := congrArg List.length hvs
              have h2 := congrArg List.length hrty
              simp only [List.length_map] at h1 h2 ⊢
              omega
            simp only [hvs, ite_true, Env.bind_ok _ _ hlen, liftExcept_ok_bind]
            exact ih (min k n) (by omega) f hf b hb (i + 1) _
              (hnext hTf) (Func.scoped_results hvf hb hi hold (hvs.trans hrty.symm)) S'
        · rename_i hg
          try simp only [hg]
          simp only [hok, ↓reduceIte]
          refine HasPath.fromState_bind
            (HasPath.fromState_lift ⟨_, (extCall_stateT_setM _ _ _ _ _).2 rfl⟩) fun _ _ hvs => ?_
          cases (extCall_stateT_setM _ _ _ _ _).1 (fromState_lift_ok hvs)

end

/-! # The run of a function with memory -/

section

variable {α β : Type} {X : ExceptT Stuck SetM (Result (α × Nat))} (g : α → β)

/-- What a function does with its ops' run has no stuck path when the run
has none. -/
theorem NoStuck.finish (h : NoStuck X) : NoStuck (Result.finish g X) :=
  NoStuck.bind h fun r _ => by cases r <;> exact NoStuck.pure'

/-- What a function does with its ops' run has a path when the run has
one. -/
theorem HasPath.finish (h : HasPath X) : HasPath (Result.finish g X) :=
  HasPath.bind h fun r _ => by cases r <;> exact HasPath.pure'

end

section

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectEffects d] [DialectMemDenote d] [DialectValidation d] {N : Type} [DecidableEq N]
  (lay : N → MemLayout) (ρ : DialectEffects.Mem d → N) (L : RunItems) {ctx : ModuleContext d} {M :
      Module d}

/-- No path of a run with memory of a function of the module `M` is stuck,
at any budget, on any argument vector, calls and recursion included,
wherever a run names the dialect's memories, when every function of `M` is
valid and runs within `M` with memory at that naming. -/
theorem Func.memNeverStuck (hv : ∀ g ∈ M.funcs, g.Valid ctx)
    (hm : ∀ g ∈ M.funcs, g.InModuleAt lay ρ L M) {f : Func d} (hf : f ∈ M.funcs)
    (args : HVector toType (f.params.map (·.2))) : NeverStuck (f.memRuns lay ρ L M args) := by
  letI := DialectMemDenote.denoteAt (d := d) lay ρ L
  intro n ⟨st, h⟩
  have hvf := hv f hf
  obtain ⟨e, he, hep⟩ := hvf.entry
  have hmem : e ∈ f.blocks := List.mem_of_mem_head? he
  have hns := NoStuck.fromState_callBody (run := fun g env os => Func.runOps M n g env os)
    (args := args.toDVals) (body := e.body) (fun args' S ha => by
      have := Module.calls_memNoStuck hv hm n f hf e hmem 0 _
        (List.length_pos_iff.2 (hvf.blocksNonEmpty e hmem))
        (Env.scoped_params hvf he hep (ha.trans (HVector.toDVals_types args))) S
      simpa only [List.drop_zero] using this) (RunItems.start d lay ρ L)
  rw [Func.memRuns_enter lay ρ L M f args n (Func.enter_entry he hep args)] at h
  exact NoStuck.finish _ (NoStuck.map Result.withState hns) st h

/-- A run with memory of a function of the module `M` has an outcome at
every budget, on any argument vector, calls and recursion included,
wherever a run names the dialect's memories, when the dialect is lawful in
its totality and every function of `M` is valid and runs within `M` with
memory at that naming. -/
theorem Func.memProgress [LawfulDialectTotal d] (hv : ∀ g ∈ M.funcs, g.Valid ctx)
    (hm : ∀ g ∈ M.funcs, g.InModuleAt lay ρ L M) {f : Func d} (hf : f ∈ M.funcs)
    (args : HVector toType (f.params.map (·.2))) : Progress (f.memRuns lay ρ L M args) := by
  letI := DialectMemDenote.denoteAt (d := d) lay ρ L
  intro n
  have hvf := hv f hf
  obtain ⟨e, he, hep⟩ := hvf.entry
  have hmem : e ∈ f.blocks := List.mem_of_mem_head? he
  have hk : HooksHaveOutcome _ d := LawfulDialectTotal.hooksTotal lay ρ L
  have hhp := HasPath.fromState_callBody (run := fun g env os => Func.runOps M n g env os)
    (args := args.toDVals) (body := e.body) hk (fun args' S ha => by
      have := Module.calls_memHasPath hv hm
        (fun g hg _ hb o ho hc => LawfulDialectTotal.total o.op ((hv g hg).typesValid hb ho) hc lay ρ L)
        (fun g hg _ hb o ho hc =>
          LawfulDialectTotal.pickTotal o.op ((hv g hg).typesValid hb ho) hc lay ρ L)
        hk n f hf e hmem 0 _ (List.length_pos_iff.2 (hvf.blocksNonEmpty e hmem))
        (Env.scoped_params hvf he hep (ha.trans (HVector.toDVals_types args))) S
      simpa only [List.drop_zero] using this) (RunItems.start d lay ρ L)
  obtain ⟨ev, hev⟩ := HasPath.finish Prod.fst (HasPath.map Result.withState hhp)
  replace hev : f.memRuns lay ρ L M args n ev := by
    rw [Func.memRuns_enter lay ρ L M f args n (Func.enter_entry he hep args)]
    exact hev
  match ev, hev with
  | .ok (.ok (.ret vs)), hev => exact ⟨.ret vs, hev⟩
  | .ok (.ok .fuelExhausted), hev => exact ⟨.fuelExhausted, hev⟩
  | .ub r, hev => exact ⟨.ub r, hev⟩
  | .ok (.error st), hev => exact absurd ⟨st, hev⟩ (Func.memNeverStuck lay ρ L hv hm hf args n)

end

end Koan
