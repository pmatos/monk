import Koan.Execution.CallPlaces

/-!
# The defaults at the places of one function

What a call does at the places of a function's signature can be the default
there even when it is not everywhere (`Func.HooksDefaultAt`): a dialect whose
hooks act only at marked places does the default at a function with no
marked place. It is so at every function of a module
(`Module.HooksDefaultOn`), or of two (`Module.HooksDefaultOn₂`), when the
module's functions are all unmarked. A call of such a function runs its
callee's body in a frame of its own, as with the default hooks
(`Func.callBody_defaults_at`), and so does a tail call in its caller's place
(`Func.tailBody_defaults_at`). A black box speaks of whole calls, so the
theorems that compare a tail call with one ask this where a tail call
reaches a black box, until #293 lets a black box speak of tail calls.
-/

namespace Koan

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] {m : Type → Type}
  [Monad m] [DialectDenote d m] [MonadFrame m]

variable (m) in
/-- What a call does at the places of `g`'s signature is the default: no
slot for a result of `g`, and each argument and result of `g` as it is,
whatever its type. A dialect whose hooks do something only at marked
places does the default at a function with no marked place. -/
structure Func.HooksDefaultAt (g : Func d) : Prop where
  resultSlot : ∀ as ∈ g.resultAttrsAll, ∀ t,
    DialectDenote.resultSlot (d := d) (m := m) as t = pure none
  enterArg : ∀ as ∈ g.paramAttrsAll, ∀ t x, DialectDenote.enterArg (d := d) (m := m) as t x = pure x
  leaveResult : ∀ as ∈ g.resultAttrsAll, ∀ t s x,
    DialectDenote.leaveResult (d := d) (m := m) as t s x = pure x

variable (m) in
/-- What a call does is the default at the places of every function of the
module `M`. -/
def Module.HooksDefaultOn (M : Module d) : Prop :=
  ∀ g ∈ M.funcs, g.HooksDefaultAt m

omit [DecidableEq d.Ty] [MonadFrame m] in
/-- What a call does is the default at the places of a function that a
module's symbol names, when it is at every function of the module. -/
theorem Module.HooksDefaultOn.func {M : Module d} (h : M.HooksDefaultOn m) {s : Name}
    {g : Func d} (hg : M.func? s = some g) : g.HooksDefaultAt m :=
  h g (List.mem_of_find?_eq_some hg)

variable (m) in
/-- What a call does is the default at the places of every function of both
modules: what a black box needs of a tail call until #293 lets it speak of
one. -/
abbrev Module.HooksDefaultOn₂ (M M' : Module d) : Prop :=
  M.HooksDefaultOn m ∧ M'.HooksDefaultOn m

omit [DecidableEq d.Ty] [MonadFrame m] in
/-- The default hooks are the default at every function. -/
theorem HooksDefault.at (h : HooksDefault d m) (g : Func d) : g.HooksDefaultAt m :=
  ⟨fun as _ t => h.resultSlot as t, fun as _ t x => h.enterArg as t x,
    fun as _ t s x => h.leaveResult as t s x⟩

omit [DecidableEq d.Ty] [MonadFrame m] in
/-- The default hooks are the default on every module. -/
theorem HooksDefault.on (h : HooksDefault d m) (M : Module d) : M.HooksDefaultOn m :=
  fun g _ => h.at g

omit [DecidableEq d.Ty] [MonadFrame m] in
/-- The default hooks are the default on every pair of modules. -/
theorem HooksDefault.on₂ (h : HooksDefault d m) (M M' : Module d) : M.HooksDefaultOn₂ m M' :=
  ⟨h.on M, h.on M'⟩

omit [DecidableEq d.Ty] [MonadFrame m] in
/-- Slots that the default makes at each of a list of places are made at
once. -/
theorem resultSlots_eq_at [LawfulMonad m] :
    ∀ (ass : List (List Attr)), (∀ as ∈ ass, ∀ t,
      DialectDenote.resultSlot (d := d) (m := m) as t = pure none) → ∀ (ts : List d.Ty), ∃ os,
      (resultSlots ass ts : m (List (Option (DVal d)))) = pure os
  | as :: ass, h, t :: ts => by
    obtain ⟨os, hos⟩ := resultSlots_eq_at ass (fun a ha => h a (List.mem_cons_of_mem _ ha)) ts
    exact ⟨none :: os, by simp [resultSlots, h as List.mem_cons_self, hos]⟩
  | [], _, _ => ⟨[], by simp [resultSlots]⟩
  | _ :: _, _, [] => ⟨[], by simp [resultSlots]⟩

omit [DecidableEq d.Ty] [MonadFrame m] in
/-- Arguments that the default gives at each of a list of places are as
they are. -/
theorem enterArgs_eq_at [LawfulMonad m] :
    ∀ (ass : List (List Attr)), (∀ as ∈ ass, ∀ t x,
      DialectDenote.enterArg (d := d) (m := m) as t x = pure x) → ∀ (vs : List (DVal d)),
      (enterArgs ass vs : m (List (DVal d))) = pure vs
  | as :: ass, h, ⟨t, x⟩ :: vs => by
    simp [enterArgs, h as List.mem_cons_self,
      enterArgs_eq_at ass (fun a ha => h a (List.mem_cons_of_mem _ ha)) vs]
  | [], _, _ => by simp [enterArgs]
  | _ :: _, _, [] => by simp [enterArgs]

omit [MonadFrame m] in
/-- Results that the default gives at each of a list of places are as they
are. -/
theorem leaveResults_eq_at [LawfulMonad m] :
    ∀ (ass : List (List Attr)), (∀ as ∈ ass, ∀ t s x,
      DialectDenote.leaveResult (d := d) (m := m) as t s x = pure x) →
      ∀ (slots : List (Option (DVal d))) (vs : List (DVal d)),
      (leaveResults ass slots vs : m (List (DVal d))) = pure vs
  | as :: ass, h, slots, ⟨t, x⟩ :: vs => by
    simp [leaveResults, h as List.mem_cons_self,
      leaveResults_eq_at ass (fun a ha => h a (List.mem_cons_of_mem _ ha)) _ vs]
  | [], _, _, _ => by simp [leaveResults]
  | _ :: _, _, _, [] => by simp [leaveResults]

/-- A call of a function at whose places the hooks do the default, whose
callee can be entered, runs the callee's body in a frame of its own. -/
theorem Func.callBody_defaults_at [LawfulMonad m]
    {run : Func d → Env d → List (Operation d) → ExceptT Stuck m (Result (List (DVal d) × Nat))}
    {g : Func d} (h : g.HooksDefaultAt m) {args : List (DVal d)} {body : List (Operation d)}
    {genv : Env d} (hen : g.enter args = .ok (body, genv)) :
    Func.callBody run g args body = inFrame (run g genv body) := by
  have hg : genv = g.bindParams args := Func.enter_env hen
  obtain ⟨os, hos⟩ := resultSlots_eq_at g.resultAttrsAll h.resultSlot g.results
  rw [Func.callBody, hos, hg]
  simp only [enterArgs_eq_at g.paramAttrsAll h.enterArg, leaveResults_eq_at g.resultAttrsAll
    h.leaveResult, ExceptT.lift_pure, pure_bind]
  congr 1
  conv => rhs; rw [← bind_pure (run g (g.bindParams args) body)]
  congr 1
  funext r
  cases r <;> rfl

omit [DecidableEq d.Ty] in
/-- A tail call of a function at whose places the hooks do the default
gives its callee its arguments as they are. -/
theorem Func.tailBody_default_at [LawfulMonad m]
    {run : Func d → Env d → List (Operation d) → ExceptT Stuck m (Result (List (DVal d) × Nat))}
    {g : Func d} (h : g.HooksDefaultAt m) {args : List (DVal d)} {body : List (Operation d)} :
    Func.tailBody run g args body = inTail (run g (g.bindParams args) body) := by
  rw [Func.tailBody, enterArgs_eq_at g.paramAttrsAll h.enterArg]
  simp only [ExceptT.lift_pure, pure_bind]

/-- A tail call of a function at whose places the hooks do the default,
whose callee can be entered, runs the callee's body from its entry
environment. -/
theorem Func.tailBody_defaults_at [LawfulMonad m]
    {run : Func d → Env d → List (Operation d) → ExceptT Stuck m (Result (List (DVal d) × Nat))}
    {g : Func d} (h : g.HooksDefaultAt m) {args : List (DVal d)} {body : List (Operation d)}
    {genv : Env d} (hen : g.enter args = .ok (body, genv)) :
    Func.tailBody run g args body = inTail (run g genv body) := by
  have hg : genv = g.bindParams args := Func.enter_env hen
  rw [Func.tailBody, enterArgs_eq_at g.paramAttrsAll h.enterArg, hg]
  simp only [ExceptT.lift_pure, pure_bind]

end Koan
