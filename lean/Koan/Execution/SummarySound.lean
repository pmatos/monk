import Koan.Execution.SummarySoundOps

/-!
# Function summaries are sound

A pass may rely on a function's summary as it relies on an op's effects,
because the summary is proved sound: an effect that it leaves out, a run
of the function does not have (ADR-2026-11-09-1541). In a dialect lawful in
its effects, for a function of a module whose functions are all valid, its
runs with memory meet both, wherever a run names the dialect's memories,
whatever its ops do to the memories:

* _No may-UB_: when its summary leaves out may-UB, no run of the function
  ends in UB, at any budget of fuel.
* _No may produce poison_: when its summary leaves out may produce poison,
  a run of the function on arguments with no poison returns no poison
  (ADR-2026-11-09-1541).

Both hold of its runs from given memories too, which is how a call runs
its callee: from the memories its caller reached. The proofs follow a run
with memory op by op, by induction on its fuel, from any memories, as the
proofs of progress with memory do, on the ops' part in
`Koan.Execution.SummarySoundOps`.
-/

namespace Koan

open SetM Memory

variable {d : Dialect}

/-! # Function summaries with memory -/

variable [TyDenote d.Ty] [DecidableEq d.Ty] [TyPoison d.Ty] [DialectSignature d] [DialectCall d]
  [DialectEffects d] [DialectValidation d] [DialectMemDenote d] [LawfulDialectEffects d]
  {N : Type} [DecidableEq N]
  (lay : N → MemLayout) (ρ : DialectEffects.Mem d → N) (L : RunItems) {ctx : ModuleContext d} {M :
      Module d}

/-- No run with memory of a function of `M` ends in UB when its summary
leaves out may-UB, at any budget of fuel, wherever a run names the dialect's
memories, when every function of `M` is valid and the dialect is lawful in
its effects. -/
theorem Module.summary_neverUB (hp : letI := DialectMemDenote.denoteAt (d := d) lay ρ L;
    LawfulDialectPlaces d N (unitsOf lay))
    (hv : ∀ g ∈ M.funcs, g.Valid ctx) {s : Name} {f : Func d}
    (hf : M.func? s = some f) (hs : (M.table.summary s).mayUB = false)
    (args : HVector toType (f.params.map (·.2))) (fuel : Nat) (r : String) :
    ¬ f.memRuns lay ρ L M args fuel (.ub r) := by
  letI := DialectMemDenote.denoteAt (d := d) lay ρ L
  intro h
  obtain ⟨e, he, hep⟩ := (hv f (List.mem_of_find?_eq_some hf)).entry
  have hen := Func.enter_entry he hep args
  rw [Func.memRuns_enter lay ρ L M f args fuel hen] at h
  unfold Result.finish at h
  rcases (run_bind _ _ _).1 h with ⟨x, _, h⟩ | ⟨_, _, he⟩ | ⟨_, hr, he⟩
  · rcases x with ⟨_, _⟩ | _ <;> cases (run_pure _ _).1 h
  · cases he
  · cases he
    have hsig : f.signatureEffects.mayUB = false :=
      Effects.Le.mayUB_false (Effects.le_trans (Effects.le_joinAll (List.mem_cons_self ..))
        (M.table.funcOwn_le_summary hf)) hs
    obtain ⟨args', S₂, hbody⟩ := Func.memCall_ub_body hp hen hsig hr
    exact Module.memOps_notUB hp hv
      (fun op hv' hc hown => LawfulDialectEffects.neverUB op hv' hc hown lay ρ L)
      fuel s f (f.bindParams args') _ S₂ r hf hs (Func.enter_ops hen).1 hbody

/-- A run with memory of a function of `M` on arguments with no poison
returns no poison when its summary leaves out may produce poison, at any
budget of fuel, wherever a run names the dialect's memories, when every
function of `M` is valid and the dialect is lawful in its effects. -/
theorem Module.summary_noPoison (hp : letI := DialectMemDenote.denoteAt (d := d) lay ρ L;
    LawfulDialectPlaces d N (unitsOf lay))
    (hv : ∀ g ∈ M.funcs, g.Valid ctx) {s : Name} {f : Func d}
    (hf : M.func? s = some f) (hs : (M.table.summary s).mayPoison = false)
    (args : HVector toType (f.params.map (·.2))) (hargs : ¬ args.Any TyPoison.IsPoison)
    (fuel : Nat) (vs : List (DVal d)) :
    f.memRuns lay ρ L M args fuel (.ok (.ok (.ret vs))) → DVals.Clean vs := by
  letI := DialectMemDenote.denoteAt (d := d) lay ρ L
  intro h
  obtain ⟨e, he, hep⟩ := (hv f (List.mem_of_find?_eq_some hf)).entry
  have hen := Func.enter_entry he hep args
  rw [Func.memRuns_enter lay ρ L M f args fuel hen] at h
  unfold Result.finish at h
  obtain ⟨hops, -⟩ := Func.enter_ops hen
  have henv := Env.Clean.params (f.params.map (·.1)) args hargs
  rcases (run_bind _ _ _).1 h with ⟨x, hx, h⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩
  · rcases x with ⟨⟨vs', S'₀⟩, k⟩ | _ <;> cases (run_pure _ _).1 h
    have hsig : f.signatureEffects.mayPoison = false :=
      Effects.Le.mayPoison_false (Effects.le_trans (Effects.le_joinAll (List.mem_cons_self ..))
        (M.table.funcOwn_le_summary hf)) hs
    obtain ⟨slots, S₁, args', S₂, vsBody, S₃, S₄, hslotsP, hcleanSlots, henterP, hcleanArgs,
      hbodyRet, htypes, hleaveP⟩ :=
      Func.memCall_ret_places hp hen vs' hsig ((HVector.clean_toDVals args).2 hargs) hx
    have hcleanEnv : Env.Clean (f.bindParams args') := by
      simpa [Func.bindParams] using
        (show Env.Clean ([] : Env d) from fun _ h => nomatch h).bind
          (f.params.map (fun p : Name × d.Ty => p.1)) hcleanArgs
    have hcleanBody : DVals.Clean vsBody :=
      Module.memOps_clean hp hv
        (fun op hv' hT hc hown => LawfulDialectEffects.makesNoPoison op hv' hc hown hT lay ρ L)
        fuel s f (f.bindParams args') e.body S₂ vsBody S₃ k hf hs hcleanEnv hops hbodyRet
    have hres : (signatureEffectsOf (d := d) f.resultAttrsAll (vsBody.map (·.1))).mayPoison = false := by
      rw [htypes]; exact Func.signatureEffects_result_mayPoison (f := f) hsig
    exact leaveResults_clean hp f.resultAttrsAll slots vsBody hres S₃ vs' S₄ hleaveP
      hcleanSlots hcleanBody
  · cases he
  · cases he

/-- No run with memory of a function of `M` from given memories ends in UB
when its summary leaves out may-UB, at any budget of fuel, wherever a run
names the dialect's memories: a call runs its callee so, from its caller's
memories. -/
theorem Module.summary_neverUB_from (hp : letI := DialectMemDenote.denoteAt (d := d) lay ρ L;
    LawfulDialectPlaces d N (unitsOf lay))
    (hv : ∀ g ∈ M.funcs, g.Valid ctx) {s : Name} {f : Func d}
    (hf : M.func? s = some f) (hs : (M.table.summary s).mayUB = false)
    (args : HVector toType (f.params.map (·.2))) (S : Memories N (unitsOf lay)) (fuel : Nat)
    (r : String) :
    letI := DialectMemDenote.denoteAt (d := d) lay ρ L
    ¬ f.memRunsFrom M (args, S) fuel (.ub r) := by
  letI := DialectMemDenote.denoteAt (d := d) lay ρ L
  intro h
  obtain ⟨⟨body, env⟩, hen, e, he, hx⟩ :=
    (Func.memRunsFrom_run (x := .ub r) (fun _ h => nomatch h)).1 h
  have hub : e = .ub r := by
    match e, hx with
    | .ub _, hx => cases hx; rfl
    | .ok (.ok (.ret _)), hx | .ok (.ok .fuelExhausted), hx | .ok (.error _), hx => cases hx
  subst hub
  have hsig : f.signatureEffects.mayUB = false :=
    Effects.Le.mayUB_false (Effects.le_trans (Effects.le_joinAll (List.mem_cons_self ..))
      (M.table.funcOwn_le_summary hf)) hs
  obtain ⟨args', S₂, hbody⟩ := Func.memCall_ub_body hp hen hsig he
  exact Module.memOps_notUB hp hv
    (fun op hv' hc hown => LawfulDialectEffects.neverUB op hv' hc hown lay ρ L)
    fuel s f (f.bindParams args') _ S₂ r hf hs (Func.enter_ops hen).1 hbody

/-- A run with memory of a function of `M` from given memories, on arguments
with no poison, returns no poison when its summary leaves out may produce
poison, at any budget of fuel, wherever a run names the dialect's memories:
a call runs its callee so, from its caller's memories. -/
theorem Module.summary_noPoison_from (hp : letI := DialectMemDenote.denoteAt (d := d) lay ρ L;
    LawfulDialectPlaces d N (unitsOf lay))
    (hv : ∀ g ∈ M.funcs, g.Valid ctx) {s : Name}
    {f : Func d} (hf : M.func? s = some f) (hs : (M.table.summary s).mayPoison = false)
    (args : HVector toType (f.params.map (·.2))) (hargs : ¬ args.Any TyPoison.IsPoison)
    (S : Memories N (unitsOf lay)) (fuel : Nat) (vs : List (DVal d))
    (S' : Memories N (unitsOf lay)) :
    letI := DialectMemDenote.denoteAt (d := d) lay ρ L
    f.memRunsFrom M (args, S) fuel (.ok (.ok (.ret (vs, S')))) → DVals.Clean vs := by
  letI := DialectMemDenote.denoteAt (d := d) lay ρ L
  intro h
  obtain ⟨⟨body, env⟩, hen, e, he, hx⟩ :=
    (Func.memRunsFrom_run (x := .ok (.ok (.ret (vs, S')))) (fun _ h => nomatch h)).1 h
  have hret : ∃ k, e = .ok (.ok (.ret ((vs, S'), k))) := by
    match e, hx with
    | .ok (.ok (.ret (_, k))), hx => cases hx; exact ⟨k, rfl⟩
    | .ub _, hx | .ok (.ok .fuelExhausted), hx | .ok (.error _), hx => cases hx
  obtain ⟨k, rfl⟩ := hret
  obtain ⟨hops, rfl⟩ := Func.enter_ops hen
  have hsig : f.signatureEffects.mayPoison = false :=
    Effects.Le.mayPoison_false (Effects.le_trans (Effects.le_joinAll (List.mem_cons_self ..))
      (M.table.funcOwn_le_summary hf)) hs
  obtain ⟨slots, S₁, args', S₂, vsBody, S₃, S₄, hslotsP, hcleanSlots, henterP, hcleanArgs,
    hbodyRet, htypes, hleaveP⟩ :=
    Func.memCall_ret_places hp hen vs hsig ((HVector.clean_toDVals args).2 hargs) he
  have hcleanEnv : Env.Clean (f.bindParams args') := by
    simpa [Func.bindParams] using
      (show Env.Clean ([] : Env d) from fun _ h => nomatch h).bind
        (f.params.map (fun p : Name × d.Ty => p.1)) hcleanArgs
  have hcleanBody : DVals.Clean vsBody :=
    Module.memOps_clean hp hv
      (fun op hv' hT hc hown => LawfulDialectEffects.makesNoPoison op hv' hc hown hT lay ρ L)
      fuel s f (f.bindParams args') body S₂ vsBody S₃ k hf hs hcleanEnv hops hbodyRet
  have hres : (signatureEffectsOf (d := d) f.resultAttrsAll (vsBody.map (·.1))).mayPoison = false := by
    rw [htypes]; exact Func.signatureEffects_result_mayPoison (f := f) hsig
  exact leaveResults_clean hp f.resultAttrsAll slots vsBody hres S₃ vs S₄ hleaveP
    hcleanSlots hcleanBody

end Koan
