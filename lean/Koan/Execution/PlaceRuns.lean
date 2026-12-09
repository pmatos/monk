import Koan.Execution.PlaceEffects

/-!
# Runs that a dialect's hooks make at the places of a signature

The obligations of `LawfulDialectPlaces` say what a place's hooks may do in
a run that names the dialect's memories. This section carries them to a
whole signature, and so to the runs that `SummarySound` and `MemoryFreeRuns`
read: a signature whose places leave out may-UB never ends in UB there, one
whose places leave out may produce poison gives no poison, and one whose
places touch no memory runs without touching it. The helpers for the state
layer's paths sit here too, beside the composition that needs them.
-/

namespace Koan

open SetM Memory

variable {d : Dialect} [TyDenote d.Ty] [TyPoison d.Ty] [DialectSignature d]
  [DialectEffects d] {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem]
  [DialectDenote d (StateT (Memories Mem unit) SetM)]

/-! # Paths of a composition -/

section

variable {σ : Type} {α β : Type}

/-- A computation that returns at once ends with its result and the state
it started from. -/
theorem StateT.run_pure_ok {a x : α} {S S' : σ} :
    (pure a : StateT σ SetM α) S (.ok (x, S')) ↔ x = a ∧ S' = S := by
  constructor
  · intro h
    injection h with hpair
    exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- A computation that ends with a result goes through its first part's
result. -/
theorem StateT.run_bind_ok {c : StateT σ SetM α} {f : α → StateT σ SetM β} {x : β} {S S' : σ} :
    (c >>= f) S (.ok (x, S')) ↔ ∃ p : α × σ, c S (.ok p) ∧ f p.1 p.2 (.ok (x, S')) := by
  constructor
  · rintro (⟨p, hc, hf⟩ | ⟨r, _, he⟩)
    · exact ⟨p, hc, hf⟩
    · cases he
  · rintro ⟨p, hc, hf⟩
    exact .inl ⟨p, hc, hf⟩

end

/-! # Places that leave out an effect -/

omit [TyDenote d.Ty] [TyPoison d.Ty] [DialectSignature d] in
/-- Where a function's result places leave out may-UB, each result's place
does. -/
theorem Func.signatureEffects_result_mayUB {f : Func d}
    (h : f.signatureEffects.mayUB = false) :
    (signatureEffectsOf (d := d) f.resultAttrsAll f.results).mayUB = false :=
  Effects.Le.mayUB_false (Effects.le_join_right _ _) h

omit [TyDenote d.Ty] [TyPoison d.Ty] [DialectSignature d] in
/-- Where a function's parameter places leave out may-UB, each parameter's
place does. -/
theorem Func.signatureEffects_param_mayUB {f : Func d}
    (h : f.signatureEffects.mayUB = false) :
    (signatureEffectsOf (d := d) f.paramAttrsAll (f.params.map (·.2))).mayUB = false :=
  Effects.Le.mayUB_false (Effects.le_join_left _ _) h

omit [TyDenote d.Ty] [DialectSignature d] in
/-- Where a function's result places leave out may produce poison, each
result's place does. -/
theorem Func.signatureEffects_result_mayPoison {f : Func d}
    (h : f.signatureEffects.mayPoison = false) :
    (signatureEffectsOf (d := d) f.resultAttrsAll f.results).mayPoison = false :=
  Effects.Le.mayPoison_false (Effects.le_join_right _ _) h

omit [TyDenote d.Ty] [DialectSignature d] in
/-- Where a function's parameter places leave out may produce poison, each
parameter's place does. -/
theorem Func.signatureEffects_param_mayPoison {f : Func d}
    (h : f.signatureEffects.mayPoison = false) :
    (signatureEffectsOf (d := d) f.paramAttrsAll (f.params.map (·.2))).mayPoison = false :=
  Effects.Le.mayPoison_false (Effects.le_join_left _ _) h

omit [TyDenote d.Ty] [TyPoison d.Ty] [DialectSignature d] in
/-- The result places of a function touching no memory do. -/
theorem Func.signatureEffects_result_noMemory {f : Func d}
    (h : f.signatureEffects.TouchesNoMemory) :
    (signatureEffectsOf (d := d) f.resultAttrsAll f.results).TouchesNoMemory :=
  Effects.TouchesNoMemory.of_le (Effects.le_join_right _ _) h

omit [TyDenote d.Ty] [TyPoison d.Ty] [DialectSignature d] in
/-- The parameter places of a function touching no memory do. -/
theorem Func.signatureEffects_param_noMemory {f : Func d}
    (h : f.signatureEffects.TouchesNoMemory) :
    (signatureEffectsOf (d := d) f.paramAttrsAll (f.params.map (·.2))).TouchesNoMemory :=
  Effects.TouchesNoMemory.of_le (Effects.le_join_left _ _) h

/-! # Runs that never end in UB -/

section

variable {α β : Type}

omit [DecidableEq Mem] in
/-- A computation that never ends in UB, then one that never does either,
never ends in UB. -/
theorem NoUB.bind {c : StateT (Memories Mem unit) SetM α}
    {f : α → StateT (Memories Mem unit) SetM β}
    (hc : NoUB c) (hf : ∀ a, NoUB (f a)) : NoUB (c >>= f) := by
  intro S r h
  rcases (show (∃ p : α × Memories Mem unit, c S (.ok p) ∧ f p.1 p.2 (.ub r)) ∨
      (∃ r', c S (.ub r') ∧
        (.ub r : Ev (β × Memories Mem unit)) = .ub r') from h)
    with ⟨⟨a, S'⟩, hc', hf'⟩ | ⟨r', hr', _⟩
  · exact hf a S' r hf'
  · exact hc S r' hr'

omit [DecidableEq Mem] in
/-- A computation that returns at once never ends in UB. -/
theorem NoUB.of_pure (a : α) : NoUB (pure a : StateT (Memories Mem unit) SetM α) := by
  have hp : (pure a : StateT (Memories Mem unit) SetM α) =
      fun S => fun e => e = .ok (a, S) := rfl
  rw [hp]
  intro S r h
  change (Ev.ub r : Ev (α × Memories Mem unit)) = Ev.ok (a, S) at h
  nomatch h

end

/-- Making a call's result slots never ends in UB when each result's place
leaves out may-UB. -/
theorem resultSlots_noUB (hp : LawfulDialectPlaces d Mem unit) :
    ∀ (ass : List (List Attr)) (ts : List d.Ty),
      (signatureEffectsOf (d := d) ass ts).mayUB = false →
      NoUB (resultSlots (m := StateT (Memories Mem unit) SetM) ass ts) := by
  intro ass
  induction ass with
  | nil =>
    intro ts _
    exact NoUB.of_pure []
  | cons as ass ih =>
    intro ts
    match ts with
    | [] =>
      intro _
      exact NoUB.of_pure []
    | t :: ts =>
      intro h
      obtain ⟨h₁, h₂⟩ := signatureEffectsOf_head_noUB h
      have hs := (hp.neverUB as t h₁).1
      have ht := ih ts h₂
      rw [resultSlots]
      exact hs.bind fun o => ht.bind fun os => NoUB.of_pure _

/-- Giving a callee its arguments never ends in UB when each parameter's
place leaves out may-UB. -/
theorem enterArgs_noUB (hp : LawfulDialectPlaces d Mem unit) :
    ∀ (ass : List (List Attr)) (vs : List (DVal d)),
      (signatureEffectsOf (d := d) ass (vs.map (·.1))).mayUB = false →
      NoUB (enterArgs (m := StateT (Memories Mem unit) SetM) ass vs) := by
  intro ass
  induction ass with
  | nil =>
    intro vs _
    exact NoUB.of_pure vs
  | cons as ass ih =>
    intro vs
    match vs with
    | [] =>
      intro _
      exact NoUB.of_pure []
    | ⟨t, x⟩ :: vs =>
      intro h
      obtain ⟨h₁, h₂⟩ := signatureEffectsOf_head_noUB h
      have hs := (hp.neverUB as t h₁).2.1 x
      have ht := ih vs h₂
      rw [enterArgs]
      exact hs.bind fun y => ht.bind fun ys => NoUB.of_pure _

/-- Giving a call its results never ends in UB when each result's place
leaves out may-UB. -/
theorem leaveResults_noUB (hp : LawfulDialectPlaces d Mem unit) [DecidableEq d.Ty] :
    ∀ (ass : List (List Attr)) (slots : List (Option (DVal d))) (vs : List (DVal d)),
      (signatureEffectsOf (d := d) ass (vs.map (·.1))).mayUB = false →
      NoUB (leaveResults (m := StateT (Memories Mem unit) SetM) ass slots vs) := by
  intro ass
  induction ass with
  | nil =>
    intro slots vs _
    exact NoUB.of_pure vs
  | cons as ass ih =>
    intro slots vs
    match vs with
    | [] =>
      intro _
      exact NoUB.of_pure []
    | ⟨t, x⟩ :: vs =>
      intro h
      obtain ⟨h₁, h₂⟩ := signatureEffectsOf_head_noUB h
      have hs := (hp.neverUB as t h₁).2.2 (slotAt t (slots.headD none)) x
      have ht := ih slots.tail vs h₂
      rw [leaveResults]
      exact hs.bind fun y => ht.bind fun ys => NoUB.of_pure _

/-! # Runs that give no poison -/

/-- Making a call's result slots gives clean slots when each result's place
leaves out may produce poison. -/
theorem resultSlots_clean (hp : LawfulDialectPlaces d Mem unit) :
    ∀ (ass : List (List Attr)) (ts : List d.Ty),
      (signatureEffectsOf (d := d) ass ts).mayPoison = false →
      ∀ S (slots : List (Option (DVal d))) S',
        resultSlots (m := StateT (Memories Mem unit) SetM) ass ts S (.ok (slots, S')) →
        SlotsClean slots := by
  intro ass
  induction ass with
  | nil =>
    intro ts _ S slots S' hrun
    have hrun' : (pure ([] : List (Option (DVal d))) :
        StateT (Memories Mem unit) SetM (List (Option (DVal d)))) S (.ok (slots, S')) := hrun
    obtain ⟨hslots, -⟩ := StateT.run_pure_ok.1 hrun'
    subst hslots
    exact fun o ho => nomatch ho
  | cons as ass ih =>
    intro ts
    match ts with
    | [] =>
      intro _ S slots S' hrun
      have hrun' : (pure ([] : List (Option (DVal d))) :
          StateT (Memories Mem unit) SetM (List (Option (DVal d)))) S (.ok (slots, S')) := hrun
      obtain ⟨hslots, -⟩ := StateT.run_pure_ok.1 hrun'
      subst hslots
      exact fun o ho => nomatch ho
    | t :: ts =>
      intro h S slots S' hrun
      obtain ⟨h₁, h₂⟩ := signatureEffectsOf_head_noPoison h
      have hs := (hp.noPoison as t h₁).1
      have ht := ih ts h₂
      rw [resultSlots] at hrun
      obtain ⟨⟨o, S₁⟩, hstep, hrun⟩ := StateT.run_bind_ok.1 hrun
      obtain ⟨⟨os, S₂⟩, hrec, hret⟩ := StateT.run_bind_ok.1 hrun
      obtain ⟨hslots, -⟩ := StateT.run_pure_ok.1 hret
      subst hslots
      have hos : SlotsClean os := ht S₁ os S₂ hrec
      intro q hq v hqv
      rcases List.mem_cons.1 hq with rfl | hq
      · rcases o with _ | y
        · cases hqv
        · have hv : v = ⟨t, y⟩ := by
            injection hqv with hpq
            exact hpq.symm
          subst hv
          exact hs S (some y) S₁ hstep y rfl
      · exact hos q hq v hqv

/-- Giving a callee its arguments gives clean values when each parameter's
place leaves out may produce poison. -/
theorem enterArgs_clean (hp : LawfulDialectPlaces d Mem unit) :
    ∀ (ass : List (List Attr)) (vs : List (DVal d)),
      (signatureEffectsOf (d := d) ass (vs.map (·.1))).mayPoison = false →
      ∀ S (args' : List (DVal d)) S',
        enterArgs (m := StateT (Memories Mem unit) SetM) ass vs S (.ok (args', S')) →
        DVals.Clean vs → DVals.Clean args' := by
  intro ass
  induction ass with
  | nil =>
    intro vs _ S args' S' hrun hvs
    have hrun' : (pure vs : StateT (Memories Mem unit) SetM (List (DVal d)))
        S (.ok (args', S')) := hrun
    obtain ⟨hargs, -⟩ := StateT.run_pure_ok.1 hrun'
    subst hargs
    exact hvs
  | cons as ass ih =>
    intro vs
    match vs with
    | [] =>
      intro _ S args' S' hrun hvs
      have hrun' : (pure ([] : List (DVal d)) :
          StateT (Memories Mem unit) SetM (List (DVal d))) S (.ok (args', S')) := hrun
      obtain ⟨hargs, -⟩ := StateT.run_pure_ok.1 hrun'
      subst hargs
      exact hvs
    | ⟨t, x⟩ :: vs =>
      intro h S args' S' hrun hvs
      obtain ⟨h₁, h₂⟩ := signatureEffectsOf_head_noPoison h
      have hs := (hp.noPoison as t h₁).2.1 x
      have ht := ih vs h₂
      rw [enterArgs] at hrun
      obtain ⟨⟨y, S₁⟩, hstep, hrun⟩ := StateT.run_bind_ok.1 hrun
      obtain ⟨⟨ys, S₂⟩, hrec, hret⟩ := StateT.run_bind_ok.1 hrun
      obtain ⟨hargs, -⟩ := StateT.run_pure_ok.1 hret
      subst hargs
      have hx : ¬ TyPoison.IsPoison x := hvs ⟨t, x⟩ List.mem_cons_self
      have hy : ¬ TyPoison.IsPoison y := hs S y S₁ hstep hx
      have hys : DVals.Clean ys := ht S₁ ys S₂ hrec (fun v hv => hvs v (List.mem_cons_of_mem _ hv))
      intro v hv
      rcases List.mem_cons.1 hv with rfl | hv
      · exact hy
      · exact hys v hv

/-- Giving a call its results gives clean values when each result's place
leaves out may produce poison. -/
theorem leaveResults_clean (hp : LawfulDialectPlaces d Mem unit) [DecidableEq d.Ty] :
    ∀ (ass : List (List Attr)) (slots : List (Option (DVal d))) (vs : List (DVal d)),
      (signatureEffectsOf (d := d) ass (vs.map (·.1))).mayPoison = false →
      ∀ S (ws : List (DVal d)) S',
        leaveResults (m := StateT (Memories Mem unit) SetM) ass slots vs S (.ok (ws, S')) →
        SlotsClean slots → DVals.Clean vs → DVals.Clean ws := by
  intro ass
  induction ass with
  | nil =>
    intro slots vs _ S ws S' hrun _ hvs
    have hrun' : (pure vs : StateT (Memories Mem unit) SetM (List (DVal d)))
        S (.ok (ws, S')) := hrun
    obtain ⟨hws, -⟩ := StateT.run_pure_ok.1 hrun'
    subst hws
    exact hvs
  | cons as ass ih =>
    intro slots vs
    match vs with
    | [] =>
      intro _ S ws S' hrun _ hvs
      have hrun' : (pure ([] : List (DVal d)) :
          StateT (Memories Mem unit) SetM (List (DVal d))) S (.ok (ws, S')) := hrun
      obtain ⟨hws, -⟩ := StateT.run_pure_ok.1 hrun'
      subst hws
      exact hvs
    | ⟨t, x⟩ :: vs =>
      intro h S ws S' hrun hslots hvs
      obtain ⟨h₁, h₂⟩ := signatureEffectsOf_head_noPoison h
      have hs := (hp.noPoison as t h₁).2.2 (slotAt t (slots.headD none)) x
      have ht := ih slots.tail vs h₂
      rw [leaveResults] at hrun
      obtain ⟨⟨y, S₁⟩, hstep, hrun⟩ := StateT.run_bind_ok.1 hrun
      obtain ⟨⟨ys, S₂⟩, hrec, hret⟩ := StateT.run_bind_ok.1 hrun
      obtain ⟨hws, -⟩ := StateT.run_pure_ok.1 hret
      subst hws
      have hx : ¬ TyPoison.IsPoison x := hvs ⟨t, x⟩ List.mem_cons_self
      have hslot := hslots.headD t
      have hy : ¬ TyPoison.IsPoison y := hs S y S₁ hstep hslot hx
      have hys : DVals.Clean ys := ht S₁ ys S₂ hrec hslots.tail
        (fun v hv => hvs v (List.mem_cons_of_mem _ hv))
      intro v hv
      rcases List.mem_cons.1 hv with rfl | hv
      · exact hy
      · exact hys v hv

end Koan
