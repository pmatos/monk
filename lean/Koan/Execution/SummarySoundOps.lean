import Koan.Execution.SummaryFixpoint
import Koan.Execution.SummaryClean
import Koan.Execution.MemoryCalls
import Koan.Execution.MemoryCallSteps
import Koan.Execution.EffectLaws
import Koan.Execution.PlaceRuns
import Koan.Execution.PlaceCalls

/-!
# Runs of ops are sound

The ops' part of the soundness of a function's summary: a run with memory
of the ops of a function of a module whose functions are valid never ends
in UB and gives no poison on operands with no poison, at a place whose
hooks meet `LawfulDialectPlaces`, when the function's summary leaves that
out. The function's summary section, on `Koan.Execution.SummarySound`,
follows these op by op.
-/

namespace Koan

open SetM Memory

/-! # Runs -/

variable {d : Dialect}

/-- An op of a block of a function is one of its ops at any depth. -/
theorem Func.mem_allOps {f : Func d} {b : Block d} (hb : b ∈ f.blocks) {o : Operation d}
    (ho : o ∈ b.body) : o ∈ f.allOps :=
  List.mem_flatMap.2 ⟨b, Block.mem_allBlocks hb, ho⟩

/-- The ops that a function starts its run with are ops of its blocks. -/
theorem Func.enter_ops [TyDenote d.Ty] [DecidableEq d.Ty] {g : Func d} {dvs : List (DVal d)}
    {body : List (Operation d)} {genv : Env d} (h : g.enter dvs = .ok (body, genv)) :
    (∀ o ∈ body, ∃ b ∈ g.blocks, o ∈ b.body) ∧ genv = (g.params.map (·.1)).zip dvs := by
  obtain ⟨e, he, -, -, hp⟩ := Func.enter_eq_ok h
  cases hp
  exact ⟨fun o ho => ⟨e, List.mem_of_mem_head? he, ho⟩, rfl⟩

variable [DialectSignature d] [DialectCall d]

omit [DialectSignature d] in
/-- An op calls the callee it names, in place or as a tail call. -/
theorem Operation.call?_of {o : Operation d} {c : Name}
    (hc : callee? o.op = some (.fixed c)) : o.call? = some c := by
  simp [Operation.call?, hc]

/-! # Runs of ops with memory, from any memories -/

section

variable {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem] [TyDenote d.Ty] [DecidableEq d.Ty]
  [TyPoison d.Ty] [DialectEffects d] [DialectValidation d]
  [DialectDenote d (StateT (Memories Mem unit) SetM)] {ctx : ModuleContext d} {M : Module d}

/-- No run with memory of ops of a function of `M` ends in UB when the
function's summary leaves out may-UB, from any of its ops on, from any
memories, at any budget, when each valid op that runs by its own rule and
leaves out may-UB never ends in UB. -/
theorem Module.memOps_notUB (hp : LawfulDialectPlaces d Mem unit)
    (hv : ∀ g ∈ M.funcs, g.Valid ctx)
    (hub : ∀ op : d.Op, TypesValid op → callee? op = none →
      (effects op).mayUB = false → ∀ args : HVector toType (sig op),
        (isTerminator op = false →
          NoUB (DialectDenote.denote (m := StateT (Memories Mem unit) SetM) op args)) ∧
        (isTerminator op = true →
          NoUB (DialectDenote.exit (m := StateT (Memories Mem unit) SetM) op args)))
    (n : Nat) :
    ∀ (s : Name) (f : Func d) (env : Env d) (os : List (Operation d)) (S : Memories Mem unit)
      (r : String), M.func? s = some f → (M.table.summary s).mayUB = false →
      (∀ o ∈ os, ∃ b ∈ f.blocks, o ∈ b.body) → ¬ (Func.memOps M n f env os S).run (.ub r) := by
  have hne : ∀ r : String, Ev.NotStuck (.ub r :
      Ev (Except Stuck (Result ((List (DVal d) × Memories Mem unit) × Nat)))) :=
    fun _ _ h => nomatch h
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro s f env os S r hf hs hos h
  have hfm : f ∈ M.funcs := List.mem_of_find?_eq_some hf
  cases n with
  | zero => cases Func.run_memOps_zero.1 h
  | succ n =>
  cases os with
  | nil => exact Func.run_memOps_nil (hne r) h
  | cons o os =>
  obtain ⟨b, hb, ho⟩ := hos o List.mem_cons_self
  have htv := (hv f hfm).typesValid hb ho
  have hown : (effects o.op).mayUB = false :=
    (M.table.effects_le_summary hf (Func.mem_allOps hb ho)).mayUB_false hs
  have htail : ∀ o' ∈ os, ∃ b ∈ f.blocks, o' ∈ b.body :=
    fun o' h' => hos o' (List.mem_cons_of_mem _ h')
  cases (Func.memStepPath_iff (hne r)).1 h with
  | exitUB _ _ hT _ hx hc => exact (hub o.op htv hc hown _).2 hT S r hx
  | goto _ _ _ _ _ hj hrun =>
    obtain ⟨_, _, _, hblk, -⟩ := Func.jump_eq_ok hj
    exact ih n (Nat.lt_succ_self n) s f _ _ _ r hf hs
      (fun o' h' => ⟨_, (Func.block?_some hblk).1, h'⟩) hrun
  | @tail _ c _ _ _ _ g _ _ _ _ _ _ _ ht hg _ hen hx =>
    cases ht with
    | picked hpc _ => exact (M.table.not_picked_of_mayUB hf hs (Func.mem_allOps hb ho) hpc).elim
    | fixed hc =>
    have hg' : M.table.func? c = some g := hg
    have hcs : (M.table.summary c).mayUB = false :=
      (M.table.summary_closed.calls s f hf o (Func.mem_allOps hb ho) c
        (Operation.call?_of hc) (by simp [hg'])).mayUB_false hs
    have hsig : g.signatureEffects.mayUB = false :=
      Effects.Le.mayUB_false (Effects.le_trans (Effects.le_joinAll (List.mem_cons_self ..))
        (M.table.funcOwn_le_summary hg')) hcs
    obtain ⟨args', S₂, hbody⟩ := Func.memTail_ub_body hp hen hsig hx
    exact ih n (Nat.lt_succ_self n) c g (g.bindParams args') _ S₂ r hg hcs
      (Func.enter_ops hen).1 hbody
  | tailPickUB _ _ _ _ hpc _ =>
    exact (M.table.not_picked_of_mayUB hf hs (Func.mem_allOps hb ho) hpc).elim
  | denoteUB _ _ hT hc hx => exact (hub o.op htv hc hown _).1 hT S r hx
  | denote _ _ _ _ _ _ hrun => exact ih n (Nat.lt_succ_self n) s f _ os _ r hf hs htail hrun
  | @callUB args c ts cargs n' S₁ g body genv r hOwn hargs hT hc hg hen hx =>
    cases hc with
    | picked hpc _ => exact (M.table.not_picked_of_mayUB hf hs (Func.mem_allOps hb ho) hpc).elim
    | fixed hc =>
    have hg' : M.table.func? c = some g := hg
    have hcs : (M.table.summary c).mayUB = false :=
      (M.table.summary_closed.calls s f hf o (Func.mem_allOps hb ho) c
        (Operation.call?_of hc) (by simp [hg'])).mayUB_false hs
    have hsig : g.signatureEffects.mayUB = false :=
      Effects.Le.mayUB_false (Effects.le_trans (Effects.le_joinAll (List.mem_cons_self ..))
        (M.table.funcOwn_le_summary hg')) hcs
    obtain ⟨args', S₂, hbody⟩ := Func.memCall_ub_body hp hen hsig hx
    exact ih n (Nat.lt_succ_self n) c g (g.bindParams args') body S₂ r hg hcs
      (Func.enter_ops hen).1 hbody
  | callRet _ _ _ hc _ _ _ _ _ hrun =>
    exact ih _ (Nat.lt_succ_of_le (Nat.le_trans (Nat.min_le_right _ _) hc.le.1)) s f _ os _ r hf hs
      htail hrun
  | extUB _ _ hT hc hg _ =>
    cases hc with
    | picked hpc _ => exact (M.table.not_picked_of_mayUB hf hs (Func.mem_allOps hb ho) hpc).elim
    | fixed hc =>
    have hg' : M.table.func? _ = none := hg
    have hall : (M.table.opOwn o).mayUB = true := by
      simp [SymbolTable.opOwn, Operation.call?_of hc, hg', Effects.callerView, Effects.join,
        Effects.all]
    have hle := M.table.summary_closed.own s f hf o (Func.mem_allOps hb ho)
    exact absurd (hle.mayUB_false hs) (by simp [hall])
  | pickUB _ _ hT hpc _ =>
    exact (M.table.not_picked_of_mayUB hf hs (Func.mem_allOps hb ho) hpc).elim

/-- A run with memory of ops of a function of `M` returns no poison when the
function's summary leaves out may produce poison and its environment has
none, from any of its ops on, from any memories, at any budget, when each
valid op with no callee that leaves out may produce poison gives no poison
on operands with none. -/
theorem Module.memOps_clean (hp : LawfulDialectPlaces d Mem unit)
    (hv : ∀ g ∈ M.funcs, g.Valid ctx)
    (hnp : ∀ op : d.Op, TypesValid op → isTerminator op = false → callee? op = none →
      (effects op).mayPoison = false → ∀ args : HVector toType (sig op),
        ¬ args.Any TyPoison.IsPoison → ∀ S rs S',
          DialectDenote.denote (m := StateT (Memories Mem unit) SetM) op args S (.ok (rs, S')) →
            ¬ rs.Any TyPoison.IsPoison)
    (n : Nat) :
    ∀ (s : Name) (f : Func d) (env : Env d) (os : List (Operation d)) (S : Memories Mem unit)
      (vs : List (DVal d)) (S' : Memories Mem unit) (k : Nat), M.func? s = some f →
      (M.table.summary s).mayPoison = false → env.Clean →
      (∀ o ∈ os, ∃ b ∈ f.blocks, o ∈ b.body) →
      (Func.memOps M n f env os S).run (.ok (.ok (.ret ((vs, S'), k)))) → DVals.Clean vs := by
  have hne : ∀ (vs : List (DVal d)) (S' : Memories Mem unit) (k : Nat),
      Ev.NotStuck (.ok (.ok (.ret ((vs, S'), k))) :
        Ev (Except Stuck (Result ((List (DVal d) × Memories Mem unit) × Nat)))) :=
    fun _ _ _ _ h => nomatch h
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro s f env os S vs S' k hf hs henv hos h
  have hfm : f ∈ M.funcs := List.mem_of_find?_eq_some hf
  cases n with
  | zero => cases Func.run_memOps_zero.1 h
  | succ n =>
  cases os with
  | nil => exact absurd h (Func.run_memOps_nil (hne vs S' k))
  | cons o os =>
  obtain ⟨b, hb, ho⟩ := hos o List.mem_cons_self
  have htv := (hv f hfm).typesValid hb ho
  have hown : (effects o.op).mayPoison = false :=
    (M.table.effects_le_summary hf (Func.mem_allOps hb ho)).mayPoison_false hs
  have htail : ∀ o' ∈ os, ∃ b ∈ f.blocks, o' ∈ b.body :=
    fun o' h' => hos o' (List.mem_cons_of_mem _ h')
  cases (Func.memStepPath_iff (hne vs S' k)).1 h with
  | ret _ hargs _ _ _ _ => exact (HVector.clean_toDVals _).2 (henv.operands hargs)
  | goto _ _ _ _ _ hj hrun =>
    obtain ⟨_, vs', _, hblk, hvs, -, -, rfl⟩ := Func.jump_eq_ok hj
    exact ih n (Nat.lt_succ_self n) s f _ _ _ vs S' k hf hs (henv.bind _ (henv.mapM_value hvs))
      (fun o' h' => ⟨_, (Func.block?_some hblk).1, h'⟩) hrun
  | @tail args c _ _ _ _ g _ _ _ _ hargs _ _ ht hg _ hen hx =>
    cases ht with
    | picked hpc _ =>
      exact (M.table.not_picked_of_mayPoison hf hs (Func.mem_allOps hb ho) hpc).elim
    | fixed hc =>
    have hg' : M.table.func? c = some g := hg
    have hcs : (M.table.summary c).mayPoison = false :=
      (M.table.summary_closed.calls s f hf o (Func.mem_allOps hb ho) c
        (Operation.call?_of hc) (by simp [hg'])).mayPoison_false hs
    obtain ⟨hops, rfl⟩ := Func.enter_ops hen
    have hsig : g.signatureEffects.mayPoison = false :=
      Effects.Le.mayPoison_false (Effects.le_trans (Effects.le_joinAll (List.mem_cons_self ..))
        (M.table.funcOwn_le_summary hg')) hcs
    obtain ⟨args', S₂, hcleanArgs, hbody⟩ := Func.memTail_ret_places hp hen hsig
      ((HVector.clean_toDVals args).2 (henv.operands hargs)) hx
    have hcleanEnv : Env.Clean (g.bindParams args') := by
      simpa [Func.bindParams] using
        (show Env.Clean ([] : Env d) from fun _ h => nomatch h).bind
          (g.params.map (fun p : Name × d.Ty => p.1)) hcleanArgs
    exact ih n (Nat.lt_succ_self n) c g _ _ _ _ _ _ hg hcs hcleanEnv hops hbody
  | @denote args rs _ _ _ hargs hT hc hx _ hrun =>
    have hrs := hnp o.op htv hT hc hown args (henv.operands hargs) _ rs _ hx
    exact ih n (Nat.lt_succ_self n) s f _ os _ vs S' k hf hs
      (henv.bind _ ((HVector.clean_toDVals rs).2 hrs)) htail hrun
  | @callRet args c ts cargs n' S₁ g body genv vsCall S'Call kCall e hOwn hargs hT hc hg hen hcallee hty hlen hrun =>
    cases hc with
    | picked hpc _ =>
      exact (M.table.not_picked_of_mayPoison hf hs (Func.mem_allOps hb ho) hpc).elim
    | fixed hc =>
    have hg' : M.table.func? c = some g := hg
    have hcs : (M.table.summary c).mayPoison = false :=
      (M.table.summary_closed.calls s f hf o (Func.mem_allOps hb ho) c
        (Operation.call?_of hc) (by simp [hg'])).mayPoison_false hs
    obtain ⟨hops, rfl⟩ := Func.enter_ops hen
    have hsig : g.signatureEffects.mayPoison = false :=
      Effects.Le.mayPoison_false (Effects.le_trans (Effects.le_joinAll (List.mem_cons_self ..))
        (M.table.funcOwn_le_summary hg')) hcs
    obtain ⟨slots, S₁, args', S₂, ws, S₃, S₄, hslotsP, hcleanSlots, henterP, hcleanArgs,
      hbody, htypes, hleaveP⟩ :=
      Func.memCall_ret_places hp hen vsCall hsig
        ((HVector.clean_toDVals args).2 (henv.operands hargs)) hcallee
    have hcleanEnv : Env.Clean (g.bindParams args') := by
      simpa [Func.bindParams] using
        (show Env.Clean ([] : Env d) from fun _ h => nomatch h).bind
          (g.params.map (fun p : Name × d.Ty => p.1)) hcleanArgs
    have hcleanWs : DVals.Clean ws := ih n (Nat.lt_succ_self n) c g (g.bindParams args') body S₂
      ws S₃ kCall hg hcs hcleanEnv hops hbody
    have hres' : (signatureEffectsOf (d := d) g.resultAttrsAll (ws.map (·.1))).mayPoison = false := by
      rw [htypes]; exact Func.signatureEffects_result_mayPoison (f := g) hsig
    have hcleanVs' : DVals.Clean vsCall :=
      leaveResults_clean hp g.resultAttrsAll slots ws hres' S₃ vsCall S₄ hleaveP
        hcleanSlots hcleanWs
    exact ih _ (Nat.lt_succ_of_le (Nat.min_le_right _ _)) s f _ os _ vs S' k hf hs
      (henv.bind _ hcleanVs') htail hrun

end
end Koan
