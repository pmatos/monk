import Koan.Execution.CallSteps

/-!
# Progress and no stuck path, with calls and recursion

A valid function's run is never stuck, and has an outcome at every budget,
when every function of its module is valid and runs within the module:
its terminators keep to the rules of the section on jumps and loops, and
each fixed callee resolves to a definition or declaration of the right type.

* An op that names its callee gives its operand and result types to
  `Module.callable`. A definition takes its exact signature. If there is no
  definition, a declaration may accept the call. With no world its rule is UB.
* An op whose callee is picked when it runs (#48) picks only symbols that
  the module can call on its operands but the first, for its results
  (`Module.callable`): its rule is UB on any other.
* A terminator that jumps names a successor that it has and gives no
  results, and a terminator that returns returns values of the function's
  result types, as for a function that runs within itself, which runs
  within every module.
* A terminator that calls is a proper tail call (ADR-2026-11-09-1553): it
  names only functions of the module whose results are the caller's
  (`Module.tailTyped`), and its rule picks only those whose result markers
  also agree with the caller's (`Module.tailCallable`).

Calls, recursion and mutual recursion are included: a run may call any
function of the module, itself among them, as often as its fuel allows.

The proof is by induction on the budget, for every function of the module
at once, from any op of any of its blocks on. Its invariant is the one of
the section on jumps: before an op, the environment holds every value in
scope at the op. A call is the one new step, and the section on what a
call step needs gives its parts:

* a declaration call is UB in the set and memory layers;
* otherwise _the callee is found_ by the module's symbol table;
* _the callee starts_ at its entry block, with its parameters bound to the
  call's operands, which have the callee's parameter types, and _at the
  start of a function, binding its parameters holds every value in scope_;
* the callee runs with fewer steps than the caller had, so the induction
  covers its run, however deep the calls go: no path of it is stuck, and
  it has one;
* _a function returns values of its result types_, which the interpreter
  checks before it returns, so the callee returns values of the call's
  result types, and _an op's results join the scope_;
* the caller goes on with the steps that the callee leaves, fewer again
  than it had, so the induction covers the rest of its run;
* a tail call's callee runs in its caller's place with fewer steps, on
  what the places of its parameters give it, so the induction covers it
  too, and what it returns the caller returns.

Showing that no path is stuck needs nothing more of the ops' semantics.
Progress needs each op that runs by its own rule, an op with no callee, to be
total, so that each step has a way to go on. An op
with a callee goes on by its callee's run, which the induction covers,
and needs no rule of its own (ADR-2026-10-29-2006). An op whose callee is
picked needs its rule that picks to be total, and then goes on by the call
of the symbol it picks, or runs out of fuel with no step left for the call.
The proof of progress is in `Koan.Execution.CallsProgress`. A callee's run that
ends with UB or out of fuel ends its caller's run so, and that is a way
for it to end.
-/

namespace Koan

open SetM

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d SetM]

/-- The ops of `f` run within the module `M`: a fixed callee resolves to a definition or
declaration accepting the operand and result types; an op whose rule picks its callee picks only
symbols that `M` can call on its other operands for its results (#48); a
tail call names, or its rule picks, only a function of `M` that takes its
operands and gives `f`'s result types (ADR-2026-11-09-1553); a
terminator that jumps names a
successor that it has, and gives no results; and a terminator that returns
returns values of `f`'s result types. -/
structure Func.InModule (M : Module d) (f : Func d) : Prop where
  calls : ∀ b ∈ f.blocks, ∀ o ∈ b.body, isTerminator o.op = false → ∀ s,
    callee? o.op = some (.fixed s) → M.callable (sig o.op) (returnTypes o.op) s = true
  picks : ∀ b ∈ f.blocks, ∀ o ∈ b.body, isTerminator o.op = false →
    callee? o.op = some .picked → ∀ args s,
      DialectDenote.pick (m := SetM) o.op (M.callable (sig o.op).tail (returnTypes o.op)) args
        (.ok s) → M.callable (sig o.op).tail (returnTypes o.op) s = true
  tails : ∀ b ∈ f.blocks, ∀ o ∈ b.body, isTerminator o.op = true → ∀ s,
    callee? o.op = some (.fixed s) → M.tailTyped (sig o.op) f.results s = true
  tailPicks : ∀ b ∈ f.blocks, ∀ o ∈ b.body, isTerminator o.op = true →
    callee? o.op = some .picked → ∀ args s,
      DialectDenote.pick (m := SetM) o.op (M.tailCallable (sig o.op).tail f.results f.resultAttrsAll) args
        (.ok s) → M.tailCallable (sig o.op).tail f.results f.resultAttrsAll s = true
  jumps : ∀ b ∈ f.blocks, ∀ o ∈ b.body, isTerminator o.op = true → ∀ args i,
    DialectDenote.exit (m := SetM) o.op args (.ok (.goto i)) →
      i < succCount o.op ∧ returnTypes o.op = []
  returns : ∀ b ∈ f.blocks, ∀ o ∈ b.body, isTerminator o.op = true → ∀ args,
    DialectDenote.exit (m := SetM) o.op args (.ok .ret) → sig o.op = f.results

/-- A function that runs within itself runs within every module: it calls
no function. -/
theorem Func.Local.inModule {f : Func d} (hl : f.Local) (M : Module d) : f.InModule M where
  calls b hb o ho _ s h := by rw [hl.noCall b hb o ho] at h; cases h
  picks b hb o ho _ h := by rw [hl.noCall b hb o ho] at h; cases h
  tails b hb o ho _ s h := by rw [hl.noCall b hb o ho] at h; cases h
  tailPicks b hb o ho _ h := by rw [hl.noCall b hb o ho] at h; cases h
  jumps := hl.jumps
  returns := hl.returns

variable [DialectValidation d] {ctx : ModuleContext d} {M : Module d}

/-- A tail call of a function that `M` can tail-call, with `n` steps for
the callee, has no stuck path, when no run of a function of `M` with at
most `n` steps is stuck from the entry of its body. -/
theorem Module.tail_noStuck (hv : ∀ g ∈ M.funcs, g.Valid ctx) {N : Nat}
    (ih : ∀ m < N + 1, ∀ f ∈ M.funcs, ∀ b ∈ f.blocks, ∀ (i : Nat) (env : Env d),
      i < b.body.length → env.Scoped f b.label i →
        NoStuck (Func.runOps (m := SetM) M m f env (b.body.drop i)))
    {ts rs : List d.Ty} {s : Name} (hok : M.tailTyped ts rs s = true)
    {us : List d.Ty} (args : HVector toType us) (hty : args.toDVals.map (·.1) = ts) {n : Nat}
    (hn : n ≤ N) :
    NoStuck (match M.func? s with
      | some g =>
        if g.results = rs then do
          let (body, _) ← liftExcept (g.enter args.toDVals)
          Func.tailOps (m := SetM) M n g args.toDVals body
        else liftExcept (stuck s!"@{s} returns values of types other than its caller's result types")
      | none => liftExcept (stuck s!"@{s} is not a function of the module, which a tail call needs") :
        ExceptT Stuck SetM (Result (List (DVal d) × Nat))) := by
  unfold Module.tailTyped at hok
  split at hok
  · rename_i g hg
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨hgp, hgr⟩ := hok
    simp only [hg]
    rw [ite_eq_left hgr]
    have hgm : g ∈ M.funcs := List.mem_of_find?_eq_some hg
    have hvg := hv g hgm
    obtain ⟨e, he, hep⟩ := hvg.entry
    have hem : e ∈ g.blocks := List.mem_of_mem_head? he
    have hty' : args.toDVals.map (·.1) = g.params.map (·.2) := hty.trans hgp.symm
    simp only [Func.enter_ok he hep hty']
    refine NoStuck.bind NoStuck.liftExcept_ok fun p hp => ?_
    cases (run_liftExcept _ _).1 hp
    refine NoStuck.tailBody fun args' hargs' => ?_
    have hns := ih n (by omega) g hgm e hem 0 (g.bindParams args')
      (List.length_pos_iff.2 (hvg.blocksNonEmpty e hem))
      (Env.scoped_params hvg he hep (hargs'.trans hty'))
    rwa [List.drop_zero] at hns
  · cases hok

/-- No path of a run of a function of the module `M` is stuck, from any op
of any of its blocks on, with an environment that holds the values in
scope there, when every function of `M` is valid and runs within `M`. -/
theorem Module.calls_noStuck (hv : ∀ g ∈ M.funcs, g.Valid ctx)
    (hm : ∀ g ∈ M.funcs, g.InModule M) (n : Nat) :
    ∀ f ∈ M.funcs, ∀ b ∈ f.blocks, ∀ (i : Nat) (env : Env d), i < b.body.length →
      env.Scoped f b.label i → NoStuck (Func.runOps (m := SetM) M n f env (b.body.drop i)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro f hf b hb i env hi hold
    cases n with
    | zero => simp only [Func.runOps]; exact NoStuck.pure'
    | succ n =>
    have hvf := hv f hf
    have ho := List.getElem_mem hi
    obtain ⟨hreg, ⟨args, hargs⟩, hrty, hlast, hnext⟩ := Func.op_ready_of_scoped hvf hb hi hold
    rw [List.drop_eq_getElem_cons hi]
    simp only [Func.runOps]
    rw [ite_eq_right (by simp [hreg])]
    refine NoStuck.bind ?_ fun args' _ => ?_
    · rw [hargs]; exact NoStuck.liftExcept_ok
    split
    · rename_i hT
      rw [ite_eq_right (by simp [hlast hT])]
      split
      · refine NoStuck.bind NoStuck.lift fun x hx => ?_
        have hex := exit_of_lift hx
        cases x with
        | ret => rw [ite_eq_left ((hm f hf).returns b hb _ ho hT args' hex)]; exact NoStuck.pure'
        | goto k =>
          obtain ⟨hk, hres⟩ := (hm f hf).jumps b hb _ ho hT args' k hex
          obtain ⟨tgt, env', hj, htm, hold'⟩ := Func.jump_ok hvf hb hi hold hT hres hk
          refine NoStuck.bind ?_ fun p hp => ?_
          · rw [hj]; exact NoStuck.liftExcept_ok
          rw [hj] at hp
          cases (run_liftExcept _ _).1 hp
          have hns := ih n (by omega) f hf tgt htm 0 env'
            (List.length_pos_iff.2 (hvf.blocksNonEmpty tgt htm)) hold'
          rwa [List.drop_zero] at hns
      · rename_i s heq
        exact Module.tail_noStuck hv ih ((hm f hf).tails b hb _ ho hT s heq) args'
          (HVector.toDVals_types args') (Nat.le_refl n)
      · rename_i heq
        refine NoStuck.bind_lift fun s hs => ?_
        cases n with
        | zero => exact NoStuck.pure'
        | succ n =>
        exact Module.tail_noStuck hv ih (Module.tailTyped_of_tailCallable ((hm f hf).tailPicks b hb _ ho hT heq args' s hs))
          args'.tail (HVector.toDVals_types _) (Nat.le_succ n)
    · rename_i hT
      have hTf : isTerminator b.body[i].op = false := by simpa using hT
      split
      · refine NoStuck.bind NoStuck.lift fun rs _ => ?_
        have hlen : (b.body[i].results.map (·.1)).length = rs.toDVals.length := by
          have h1 := congrArg List.length (HVector.toDVals_types rs)
          have h2 := congrArg List.length hrty
          simp only [List.length_map] at h1 h2 ⊢
          omega
        refine NoStuck.bind ?_ fun env' henv' => ?_
        · rw [Env.bind_ok _ _ hlen]; exact NoStuck.liftExcept_ok
        rw [Env.bind_ok _ _ hlen] at henv'
        cases (run_liftExcept _ _).1 henv'
        exact ih n (by omega) f hf b hb (i + 1) _ (hnext hTf)
          (Func.scoped_next hvf hb hi hold rs hrty)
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
          have hty : args'.toDVals.map (·.1) = g.params.map (·.2) :=
            (HVector.toDVals_types args').trans hgp.symm
          rw [Func.callWith_ok (Func.enter_ok he hep hty)]
          have hns : NoStuck (Func.callOps (m := SetM) M n g _ e.body) :=
            NoStuck.callBody fun vs ht => by
              have h := ih n (by omega) g hgm e hem 0 _
                (List.length_pos_iff.2 (hvg.blocksNonEmpty e hem))
                (Env.scoped_params hvg he hep (ht.trans hty))
              rwa [List.drop_zero] at h
          refine NoStuck.bind hns fun r hr => ?_
          match r, hr with
          | .fuelExhausted, _ => exact NoStuck.pure'
          | .ret (vs, k), hr =>
            have hvs : vs.map (·.1) = returnTypes b.body[i].op :=
              (ReturnsTypes.callBody (fun env => Func.runOps_returns M n g env _) vs k hr).trans hgr
            have hlen : (b.body[i].results.map (·.1)).length = vs.length := by
              have h1 := congrArg List.length hvs
              have h2 := congrArg List.length hrty
              simp only [List.length_map] at h1 h2 ⊢
              omega
            simp only [hvs, ite_true, Env.bind_ok _ _ hlen]
            refine NoStuck.bind NoStuck.liftExcept_ok fun env' henv' => ?_
            cases (run_liftExcept _ _).1 henv'
            exact ih (min k n) (Nat.lt_succ_of_le (Nat.min_le_right _ _)) f hf b hb (i + 1) _
              (hnext hTf) (Func.scoped_results hvf hb hi hold (hvs.trans hrty.symm))
        · rename_i hg
          try simp only [hg]
          simp only [hok, ↓reduceIte]
          exact NoStuck.bind_lift fun _ hvs => by cases hvs
      · rename_i heq
        refine NoStuck.bind_lift fun s hs => ?_
        cases n with
        | zero => exact NoStuck.pure'
        | succ n =>
        dsimp only
        have hok := (hm f hf).picks b hb _ ho hTf heq args' s hs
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
          have hty : args'.tail.toDVals.map (·.1) = g.params.map (·.2) := by
            rw [HVector.toDVals_types]; exact hgp.symm
          rw [Func.callWith_ok (Func.enter_ok he hep hty)]
          have hns : NoStuck (Func.callOps (m := SetM) M n g _ e.body) :=
            NoStuck.callBody fun vs ht => by
              have h := ih n (by omega) g hgm e hem 0 _
                (List.length_pos_iff.2 (hvg.blocksNonEmpty e hem))
                (Env.scoped_params hvg he hep (ht.trans hty))
              rwa [List.drop_zero] at h
          refine NoStuck.bind hns fun r hr => ?_
          match r, hr with
          | .fuelExhausted, _ => exact NoStuck.pure'
          | .ret (vs, k), hr =>
            have hvs : vs.map (·.1) = returnTypes b.body[i].op :=
              (ReturnsTypes.callBody (fun env => Func.runOps_returns M n g env _) vs k hr).trans hgr
            have hlen : (b.body[i].results.map (·.1)).length = vs.length := by
              have h1 := congrArg List.length hvs
              have h2 := congrArg List.length hrty
              simp only [List.length_map] at h1 h2 ⊢
              omega
            simp only [hvs, ite_true, Env.bind_ok _ _ hlen]
            refine NoStuck.bind NoStuck.liftExcept_ok fun env' henv' => ?_
            cases (run_liftExcept _ _).1 henv'
            exact ih (min k n) (by omega) f hf b hb (i + 1) _
              (hnext hTf) (Func.scoped_results hvf hb hi hold (hvs.trans hrty.symm))
        · rename_i hg
          try simp only [hg]
          simp only [hok, ↓reduceIte]
          exact NoStuck.bind_lift fun _ hvs => by cases hvs

/-- No path of a run of a function of the module `M` is stuck, at any
budget, on any argument vector, calls and recursion included, when every
function of `M` is valid and runs within `M`. -/
theorem Func.neverStuck_of_inModule (hv : ∀ g ∈ M.funcs, g.Valid ctx)
    (hm : ∀ g ∈ M.funcs, g.InModule M) {f : Func d} (hf : f ∈ M.funcs)
    (args : HVector toType (f.params.map (·.2))) : NeverStuck (f.runs M args) := by
  intro n ⟨st, h⟩
  have hvf := hv f hf
  obtain ⟨e, he, hep⟩ := hvf.entry
  have hmem : e ∈ f.blocks := List.mem_of_mem_head? he
  have hns : NoStuck (Func.callOps (m := SetM) M n f args.toDVals e.body) :=
    NoStuck.callBody fun vs ht => by
      have h := Module.calls_noStuck hv hm n f hf e hmem 0 _
        (List.length_pos_iff.2 (hvf.blocksNonEmpty e hmem))
        (Env.scoped_params hvf he hep (ht.trans (HVector.toDVals_types args)))
      rwa [List.drop_zero] at h
  rcases (Func.run_run M f args n _).1 h with ⟨p, hp, e', he', hd⟩ | ⟨_, hst, _⟩
  · rw [Func.enter_entry he hep] at hp
    cases hp
    match e', he', hd with
    | .ok (.error st'), he', _ => exact hns st' he'
    | .ok (.ok (.ret _)), _, hd | .ok (.ok .fuelExhausted), _, hd | .ub _, _, hd => cases hd
  · rw [Func.enter_entry he hep] at hst
    cases hst

end Koan
