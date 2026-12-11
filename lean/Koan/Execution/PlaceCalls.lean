import Koan.Execution.PlaceRuns
import Koan.Execution.MemoryCallSteps
import Koan.Execution.MemoryCallPath
import Koan.Execution.MemoryFree

/-!
# A call whose places touch no memory

A call with memory runs its dialect's hooks at the places of its callee's
signature, in the caller's frame and the callee's (`Func.MemCallPath`). When
every place of the signature touches no memory, the hooks leave the memories
as they are, so a call from any memories ends with the memories it started
from, and from any others with those others. A dialect states which places
touch no memory in `DialectEffects.placeEffects`; `PlacesIgnoreMemory` says
its hooks keep the memories there.

The composition lemmas carry that from one place to a whole signature, and
then to the call: with a callee's places and ops touching no memory, a call
of it ignores the memories. That is what lets the theorems on runs that
touch no memory drop their assumption that the hooks are the defaults
(stage 3d-1 of #53).
-/

namespace Koan

open SetM Memory

variable {d : Dialect} [TyDenote d.Ty] [TyPoison d.Ty] [DialectSignature d] [DialectCall d]
  [DialectEffects d] {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem]
  [DialectDenote d (StateT (Memories Mem unit) SetM)]

/-- A dialect's hooks at the places of a signature keep the memories where
a place touches no memory: making a slot, giving an argument and giving a
result all ignore the memories there. -/
def PlacesIgnoreMemory (d : Dialect) [TyDenote d.Ty] [DialectSignature d] [DialectEffects d]
    (Mem : Type) (unit : Mem → Nat)
    [DialectDenote d (StateT (Memories Mem unit) SetM)] : Prop :=
  ∀ (as : List Attr) (t : d.Ty), (placeEffects (d := d) as t).TouchesNoMemory →
    IgnoresMemory (DialectDenote.resultSlot (d := d)
        (m := StateT (Memories Mem unit) SetM) as t) ∧
      (∀ x : toType t, IgnoresMemory (DialectDenote.enterArg (d := d)
        (m := StateT (Memories Mem unit) SetM) as t x)) ∧
      (∀ (slot : Option (toType t)) (x : toType t),
        IgnoresMemory (DialectDenote.leaveResult (d := d)
          (m := StateT (Memories Mem unit) SetM) as t slot x))

/-! # Composing the memories -/

section

variable {σ α β : Type}

/-- A computation that returns at once ignores the memories. -/
theorem IgnoresMemory.of_pure (a : α) : IgnoresMemory (pure a : StateT σ SetM α) := by
  have hp : (pure a : StateT σ SetM α) = fun S => fun e => e = .ok (a, S) := rfl
  rw [hp]
  refine ⟨fun S r h T => ?_, fun S b S' h => ?_⟩
  · exact nomatch h
  · change (Ev.ok (b, S') : Ev (α × σ)) = Ev.ok (a, S) at h
    injection h with hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    exact ⟨rfl, fun T => rfl⟩

/-- A computation that ignores the memories, then one that does too,
ignores them. -/
theorem IgnoresMemory.bind {c : StateT σ SetM α} {f : α → StateT σ SetM β}
    (hc : IgnoresMemory c) (hf : ∀ a, IgnoresMemory (f a)) : IgnoresMemory (c >>= f) := by
  refine ⟨fun S r h T => ?_, fun S b S' h => ?_⟩
  · rcases (show (∃ p : α × σ, c S (.ok p) ∧ f p.1 p.2 (.ub r)) ∨
        (∃ r', c S (.ub r') ∧ (.ub r : Ev (β × σ)) = .ub r') from h) with
      ⟨⟨a, S''⟩, hc', hf'⟩ | ⟨r', hr', he⟩
    · obtain ⟨hS, hT⟩ := hc.2 S a S'' hc'
      subst hS
      exact show (∃ p : α × σ, c T (.ok p) ∧ f p.1 p.2 (.ub r)) ∨
          (∃ r', c T (.ub r') ∧ (.ub r : Ev (β × σ)) = .ub r') from
        Or.inl ⟨(a, T), hT T, (hf a).1 S'' r hf' T⟩
    · cases he
      exact show (∃ p : α × σ, c T (.ok p) ∧ f p.1 p.2 (.ub r)) ∨
          (∃ r', c T (.ub r') ∧ (.ub r : Ev (β × σ)) = .ub r') from
        Or.inr ⟨r, hc.1 S r hr' T, rfl⟩
  · rcases (show (∃ p : α × σ, c S (.ok p) ∧ f p.1 p.2 (.ok (b, S'))) ∨
        (∃ r', c S (.ub r') ∧ (.ok (b, S') : Ev (β × σ)) = .ub r') from h) with
      ⟨⟨a, S''⟩, hc', hf'⟩ | ⟨r', _, he⟩
    · obtain ⟨hS, hTf⟩ := (hf a).2 S'' b S' hf'
      obtain ⟨hS', hTc⟩ := hc.2 S a S'' hc'
      subst hS
      subst hS'
      refine ⟨rfl, fun T => ?_⟩
      exact Or.inl ⟨(a, T), hTc T, hTf T⟩
    · cases he

end

section

omit [TyPoison d.Ty] [DialectCall d] [DecidableEq Mem] in
/-- Making a call's result slots ignores the memories when each result's
place touches none. -/
theorem resultSlots_ignoresMemory (hp : PlacesIgnoreMemory d Mem unit) :
    ∀ (ass : List (List Attr)) (ts : List d.Ty),
      (signatureEffectsOf (d := d) ass ts).TouchesNoMemory →
      IgnoresMemory (resultSlots (m := StateT (Memories Mem unit) SetM) ass ts) := by
  intro ass
  induction ass with
  | nil =>
    intro ts _
    exact IgnoresMemory.of_pure []
  | cons as ass ih =>
    intro ts
    match ts with
    | [] =>
      intro _
      exact IgnoresMemory.of_pure []
    | t :: ts =>
      intro h
      obtain ⟨h₁, h₂⟩ := signatureEffectsOf_head_noMemory h
      have hs := (hp as t h₁).1
      have ht := ih ts h₂
      rw [resultSlots]
      exact hs.bind fun o => ht.bind fun os => IgnoresMemory.of_pure _

omit [TyPoison d.Ty] [DialectCall d] [DecidableEq Mem] in
/-- Giving a callee its arguments ignores the memories when each
parameter's place touches none. -/
theorem enterArgs_ignoresMemory (hp : PlacesIgnoreMemory d Mem unit) :
    ∀ (ass : List (List Attr)) (vs : List (DVal d)),
      (signatureEffectsOf (d := d) ass (vs.map (·.1))).TouchesNoMemory →
      IgnoresMemory (enterArgs (m := StateT (Memories Mem unit) SetM) ass vs) := by
  intro ass
  induction ass with
  | nil =>
    intro vs _
    exact IgnoresMemory.of_pure vs
  | cons as ass ih =>
    intro vs
    match vs with
    | [] =>
      intro _
      exact IgnoresMemory.of_pure []
    | ⟨t, x⟩ :: vs =>
      intro h
      obtain ⟨h₁, h₂⟩ := signatureEffectsOf_head_noMemory h
      have hs := (hp as t h₁).2.1 x
      have ht := ih vs h₂
      rw [enterArgs]
      exact hs.bind fun y => ht.bind fun ys => IgnoresMemory.of_pure _

omit [TyPoison d.Ty] [DialectCall d] [DecidableEq Mem] in
/-- Giving a call its results ignores the memories when each result's
place touches none. -/
theorem leaveResults_ignoresMemory (hp : PlacesIgnoreMemory d Mem unit)
    [DecidableEq d.Ty] :
    ∀ (ass : List (List Attr)) (slots : List (Option (DVal d))) (vs : List (DVal d)),
      (signatureEffectsOf (d := d) ass (vs.map (·.1))).TouchesNoMemory →
      IgnoresMemory (leaveResults (m := StateT (Memories Mem unit) SetM) ass slots vs) := by
  intro ass
  induction ass with
  | nil =>
    intro slots vs _
    exact IgnoresMemory.of_pure vs
  | cons as ass ih =>
    intro slots vs
    match vs with
    | [] =>
      intro _
      exact IgnoresMemory.of_pure []
    | ⟨t, x⟩ :: vs =>
      intro h
      obtain ⟨h₁, h₂⟩ := signatureEffectsOf_head_noMemory h
      have hs := (hp as t h₁).2.2 (slotAt t (slots.headD none)) x
      have ht := ih slots.tail vs h₂
      rw [leaveResults]
      exact hs.bind fun y => ht.bind fun ys => IgnoresMemory.of_pure _

end

/-- A path that does not return is the same with its memories replaced. -/
theorem Ev.mapRet_eq_self {β : Type} {g : β → β} :
    ∀ {e : Ev (Except Stuck (Result β))}, (∀ p, e ≠ .ok (.ok (.ret p))) → e.mapRet g = e
  | .ub _, _ => rfl
  | .ok (.ok .fuelExhausted), _ => rfl
  | .ok (.error _), _ => rfl
  | .ok (.ok (.ret p)), h => absurd rfl (h p)

/-! # A call -/

section

variable {M : Module d} {n : Nat} {g : Func d} {args : List (DVal d)} {body : List (Operation d)}
  {genv : Env d} {S T : Memories Mem unit}

omit [TyPoison d.Ty] in
/-- A call with memory from `S` ends where its places and its callee's ops
say, and the same end is a path from `T` with its memories, when each place
of the callee's signature touches no memory and its callee's ops ignore the
memories. -/
theorem Func.memCall_ignoresMemory (hp : PlacesIgnoreMemory d Mem unit) [DecidableEq d.Ty]
    (hsig : g.signatureEffects.TouchesNoMemory)
    (hen : g.enter args = .ok (body, genv))
    (hret : ∀ (args' : List (DVal d)) (vs : List (DVal d)) (k : Nat) (S'' : Memories Mem unit),
      (Func.memOps M n g (g.bindParams args') body S.enter).run
        (.ok (.ok (.ret ((vs, S''), k)))) → vs.map (·.1) = g.results)
    (hops : ∀ (args' : List (DVal d))
      (e : Ev (Except Stuck (Result ((List (DVal d) × Memories Mem unit) × Nat)))),
      Ev.NotStuck e → (Func.memOps M n g (g.bindParams args') body S.enter).run e →
      e.mapRet (atMemSteps S.enter) = e ∧
        (Func.memOps M n g (g.bindParams args') body T.enter).run
          (e.mapRet (atMemSteps T.enter)))
    {e : Ev (Except Stuck (Result ((List (DVal d) × Memories Mem unit) × Nat)))}
    (hne : Ev.NotStuck e) (h : (Func.memCall M n g args body S).run e) :
    e.mapRet (atMemSteps S) = e ∧
      (Func.memCall M n g args body T).run (e.mapRet (atMemSteps T)) := by
  obtain ⟨_, _, _, hty, _⟩ := Func.enter_eq_ok hen
  have hres := Func.signatureEffects_result_noMemory hsig
  have hpar := Func.signatureEffects_param_noMemory hsig
  have hpar' : (signatureEffectsOf (d := d) g.paramAttrsAll (args.map (·.1))).TouchesNoMemory := by
    rw [hty]; exact hpar
  have hslots := resultSlots_ignoresMemory hp g.resultAttrsAll g.results hres
  have henter := enterArgs_ignoresMemory hp g.paramAttrsAll args hpar'
  cases (Func.memCall_iff (d := d) (M := M) (n := n) (g := g) (args := args)
    (body := body) (S := S)).1 h with
  | @slotUB r hr =>
    exact ⟨rfl, (Func.memCall_iff).2 (.slotUB (hslots.1 S r hr T))⟩
  | @enterUB slots S₁ r hs he =>
    obtain ⟨hS₁, hT⟩ := hslots.2 S slots S₁ hs
    subst S₁
    exact ⟨rfl, (Func.memCall_iff).2 (.enterUB (hT T) (henter.1 S.enter r he T.enter))⟩
  | @body slots S₁ args' S₂ e₀ hs he hr hno =>
    obtain ⟨hS₁, hT⟩ := hslots.2 S slots S₁ hs
    subst S₁
    obtain ⟨hS₂, eT⟩ := henter.2 S.enter args' S₂ he
    subst S₂
    obtain ⟨-, hbT⟩ := hops args' _ hne hr
    refine ⟨Ev.mapRet_eq_self hno, (Func.memCall_iff).2
      (.body (hT T) (eT T.enter) ?_ (by
        simpa only [Ev.mapRet_eq_self hno] using hno))⟩
    simpa only [Ev.mapRet_eq_self hno] using hbT
  | @leaveUB slots S₁ args' S₂ vs S₃ k r hs he hr hc =>
    obtain ⟨hS₁, hT⟩ := hslots.2 S slots S₁ hs
    subst S₁
    obtain ⟨hS₂, eT⟩ := henter.2 S.enter args' S₂ he
    subst S₂
    obtain ⟨hmap, hbT⟩ := hops args' (.ok (.ok (.ret ((vs, S₃), k)))) (Ev.notStuck_ok _) hr
    have hS₃ : S.enter = S₃ := by simpa [Ev.mapRet, atMemSteps] using hmap
    subst S₃
    have hres' : (signatureEffectsOf (d := d) g.resultAttrsAll (vs.map (·.1))).TouchesNoMemory := by
      rw [hret args' vs k S.enter hr]; exact hres
    exact ⟨rfl, (Func.memCall_iff).2 (.leaveUB (hT T) (eT T.enter) hbT
      ((leaveResults_ignoresMemory hp g.resultAttrsAll slots vs hres').1 S.enter r hc T.enter))⟩
  | @ret slots S₁ args' S₂ vs S₃ k ws S₄ hs he hr hc =>
    obtain ⟨hS₁, hT⟩ := hslots.2 S slots S₁ hs
    subst S₁
    obtain ⟨hS₂, eT⟩ := henter.2 S.enter args' S₂ he
    subst S₂
    obtain ⟨hmap, hbT⟩ := hops args' (.ok (.ok (.ret ((vs, S₃), k)))) (Ev.notStuck_ok _) hr
    have hS₃ : S.enter = S₃ := by simpa [Ev.mapRet, atMemSteps] using hmap
    subst S₃
    have hres' : (signatureEffectsOf (d := d) g.resultAttrsAll (vs.map (·.1))).TouchesNoMemory := by
      rw [hret args' vs k S.enter hr]; exact hres
    obtain ⟨hS₄, hTleave⟩ :=
      (leaveResults_ignoresMemory hp g.resultAttrsAll slots vs hres').2 S.enter ws S₄ hc
    refine ⟨?_, (Func.memCall_iff).2 (.ret (hT T) (eT T.enter) hbT (hTleave T.enter))⟩
    simp only [Ev.mapRet, atMemSteps, hS₄, Memory.Memories.exit_enter]

omit [TyPoison d.Ty] [DialectEffects d] in
/-- A run of a function's ops with memory returns values of its result
types. -/
theorem Func.memOps_returns (M : Module d) (n : Nat) (g : Func d) (env : Env d)
    (body : List (Operation d)) {S : Memories Mem unit} {vs : List (DVal d)} {k : Nat}
    {S' : Memories Mem unit} [DecidableEq d.Ty] :
    (Func.memOps M n g env body S).run (.ok (.ok (.ret ((vs, S'), k)))) →
      vs.map (·.1) = g.results := by
  intro h
  have h' : (fromState (Func.runOps (m := StateT (Memories Mem unit) SetM) M n g env body) S).run
      (.ok (.ok (.ret (vs, k), S'))) :=
    (runFrom_ret_iff (x := Func.runOps (m := StateT (Memories Mem unit) SetM) M n g env body)
      (S := S)).1 h
  exact Func.runOps_memReturns M n g env body S vs k S' h'

/-- A call that ends in UB has a callee's body that does, when each place of
the callee's signature leaves out may-UB. -/
theorem Func.memCall_ub_body (hp : LawfulDialectPlaces d Mem unit) [DecidableEq d.Ty]
    {M : Module d} {n : Nat} {g : Func d} {args : List (DVal d)} {body : List (Operation d)}
    {genv : Env d} (hen : g.enter args = .ok (body, genv))
    {S : Memories Mem unit} {r : String}
    (hsig : g.signatureEffects.mayUB = false)
    (h : (Func.memCall M n g args body S).run (.ub r)) :
    ∃ (args' : List (DVal d)) (S₂ : Memories Mem unit),
      (Func.memOps M n g (g.bindParams args') body S₂).run (.ub r) := by
  obtain ⟨_, _, _, hty, _⟩ := Func.enter_eq_ok hen
  have hres := Func.signatureEffects_result_mayUB hsig
  have hpar := Func.signatureEffects_param_mayUB hsig
  have hpar' : (signatureEffectsOf (d := d) g.paramAttrsAll (args.map (·.1))).mayUB = false := by
    rw [hty]; exact hpar
  have hslots := resultSlots_noUB hp g.resultAttrsAll g.results hres
  have henter := enterArgs_noUB hp g.paramAttrsAll args hpar'
  cases (Func.memCall_iff (d := d) (M := M) (n := n) (g := g) (args := args)
    (body := body) (S := S)).1 h with
  | @slotUB r hr => exact absurd hr (hslots S r)
  | @enterUB slots S₁ r hs he => exact absurd he (henter S₁.enter r)
  | @body slots S₁ args' S₂ e hs he hr hno => exact ⟨args', S₂, hr⟩
  | @leaveUB slots S₁ args' S₂ vs S₃ k' r hs he hr hc =>
    have hty' := Func.memOps_returns M n g (g.bindParams args') body hr
    have hres' : (signatureEffectsOf (d := d) g.resultAttrsAll (vs.map (·.1))).mayUB = false := by
      rw [hty']; exact hres
    exact absurd hc (leaveResults_noUB hp g.resultAttrsAll slots vs hres' S₃ r)

/-- A call that returns gives the slots, the arguments and the results its
places ran, and its callee's ops return clean values when the arguments
have none, wherever a place of the callee's signature leaves out may
produce poison. -/
theorem Func.memCall_ret_places (hp : LawfulDialectPlaces d Mem unit) [DecidableEq d.Ty]
    {M : Module d} {n : Nat} {g : Func d} {args : List (DVal d)} {body : List (Operation d)}
    {genv : Env d} (hen : g.enter args = .ok (body, genv))
    {S : Memories Mem unit} {k : Nat} (ws : List (DVal d)) {S' : Memories Mem unit}
    (hsig : g.signatureEffects.mayPoison = false) (hargs : DVals.Clean args)
    (h : (Func.memCall M n g args body S).run (.ok (.ok (.ret ((ws, S'), k))))) :
    ∃ (slots : List (Option (DVal d))) (S₁ : Memories Mem unit) (args' : List (DVal d))
      (S₂ : Memories Mem unit) (vs : List (DVal d)) (S₃ : Memories Mem unit)
      (S₄ : Memories Mem unit),
      resultSlots (m := StateT (Memories Mem unit) SetM) g.resultAttrsAll g.results S
        (.ok (slots, S₁)) ∧
      SlotsClean slots ∧
      enterArgs (m := StateT (Memories Mem unit) SetM) g.paramAttrsAll args S₁.enter
        (.ok (args', S₂)) ∧
      DVals.Clean args' ∧
      (Func.memOps M n g (g.bindParams args') body S₂).run
        (.ok (.ok (.ret ((vs, S₃), k)))) ∧
      vs.map (·.1) = g.results ∧
      leaveResults (m := StateT (Memories Mem unit) SetM) g.resultAttrsAll slots vs S₃
        (.ok (ws, S₄)) := by
  obtain ⟨_, _, _, hty, _⟩ := Func.enter_eq_ok hen
  have hres := Func.signatureEffects_result_mayPoison hsig
  have hpar := Func.signatureEffects_param_mayPoison hsig
  have hpar' : (signatureEffectsOf (d := d) g.paramAttrsAll (args.map (·.1))).mayPoison = false := by
    rw [hty]; exact hpar
  cases (Func.memCall_iff (d := d) (M := M) (n := n) (g := g) (args := args)
    (body := body) (S := S)).1 h with
  | @body slots S₁ args' S₂ e hs he hr hno => exact absurd rfl (hno ((ws, S'), k))
  | @ret slots S₁ args' S₂ vs S₃ k' ws' S₄ hs he hr hc =>
    have hslots := resultSlots_clean hp g.resultAttrsAll g.results hres S slots S₁ hs
    have hargs' := enterArgs_clean hp g.paramAttrsAll args hpar' S₁.enter args' S₂ he hargs
    have hrty := Func.memOps_returns M n g (g.bindParams args') body hr
    exact ⟨slots, S₁, args', S₂, vs, S₃, S₄, hs, hslots, he, hargs', hr, hrty, hc⟩

/-- A tail call that ends in UB has a callee's body that does, when each
place of the callee's parameters leaves out may-UB. -/
theorem Func.memTail_ub_body (hp : LawfulDialectPlaces d Mem unit) [DecidableEq d.Ty]
    {M : Module d} {n : Nat} {g : Func d} {args : List (DVal d)} {body : List (Operation d)}
    {genv : Env d} (hen : g.enter args = .ok (body, genv)) {S : Memories Mem unit} {r : String}
    (hsig : g.signatureEffects.mayUB = false) (h : (Func.memTail M n g args body S).run (.ub r)) :
    ∃ (args' : List (DVal d)) (S₂ : Memories Mem unit),
      (Func.memOps M n g (g.bindParams args') body S₂).run (.ub r) := by
  obtain ⟨_, _, _, hty, _⟩ := Func.enter_eq_ok hen
  have hpar : (signatureEffectsOf (d := d) g.paramAttrsAll (args.map (·.1))).mayUB = false := by
    rw [hty]; exact Func.signatureEffects_param_mayUB hsig
  rcases Func.memTail_iff.1 h with ⟨r, he, -⟩ | ⟨args', S₂, -, hr⟩
  · exact absurd he (enterArgs_noUB hp g.paramAttrsAll args hpar _ r)
  · exact ⟨args', S₂, hr⟩

/-- A tail call that returns has a callee whose ops return what it does,
on clean arguments when the call's are, wherever a place of the callee's
parameters leaves out may produce poison. -/
theorem Func.memTail_ret_places (hp : LawfulDialectPlaces d Mem unit) [DecidableEq d.Ty]
    {M : Module d} {n : Nat} {g : Func d} {args : List (DVal d)} {body : List (Operation d)}
    {genv : Env d} (hen : g.enter args = .ok (body, genv)) {S : Memories Mem unit} {k : Nat}
    {ws : List (DVal d)} {S' : Memories Mem unit} (hsig : g.signatureEffects.mayPoison = false)
    (hargs : DVals.Clean args) (h : (Func.memTail M n g args body S).run (.ok (.ok (.ret ((ws, S'), k))))) :
    ∃ (args' : List (DVal d)) (S₂ : Memories Mem unit), DVals.Clean args' ∧
      (Func.memOps M n g (g.bindParams args') body S₂).run (.ok (.ok (.ret ((ws, S'), k)))) := by
  obtain ⟨_, _, _, hty, _⟩ := Func.enter_eq_ok hen
  have hpar : (signatureEffectsOf (d := d) g.paramAttrsAll (args.map (·.1))).mayPoison = false := by
    rw [hty]; exact Func.signatureEffects_param_mayPoison hsig
  rcases Func.memTail_iff.1 h with ⟨_, _, hE⟩ | ⟨args', S₂, he, hr⟩
  · cases hE
  · exact ⟨args', S₂, enterArgs_clean hp g.paramAttrsAll args hpar _ args' S₂ he hargs, hr⟩

omit [TyPoison d.Ty] [DialectCall d] [DecidableEq Mem] in
/-- A dialect whose hooks do the defaults at the places of a signature
keeps the memories there: doing a hook's default does. -/
theorem PlacesIgnoreMemory.of_memHooksDefault [DialectMemDenote d] (h : MemHooksDefault d) :
    ∀ {N : Type} [DecidableEq N] (lay : N → MemLayout)
      (ρ : DialectEffects.Mem d → N) (L : RunItems),
      letI := DialectMemDenote.denoteAt (d := d) lay ρ L
      PlacesIgnoreMemory d N (unitsOf lay) := by
  intro N _ lay ρ L
  letI := DialectMemDenote.denoteAt (d := d) lay ρ L
  intro as t _
  refine ⟨?_, ?_, ?_⟩
  · rw [(h lay ρ L).resultSlot]; exact IgnoresMemory.of_pure none
  · intro x; rw [(h lay ρ L).enterArg]; exact IgnoresMemory.of_pure x
  · intro slot x; rw [(h lay ρ L).leaveResult]; exact IgnoresMemory.of_pure x

end

end Koan
