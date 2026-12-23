import Koan.Execution.MemoryRefineDown
import Koan.Execution.MemoryCalleeAllowed

/-!
# A callee's run out of fuel or return with memory, allowed below

The pieces of the proof that every path of the target with memory that
runs out of fuel or returns is allowed below
(`Koan.Execution.MemoryRefineBelow`) that are about one call. They are
those of `Koan.Execution.MemoryCalleeAllowed`, for a source that allows a
path at a budget: runs of ops are related as `MemTailCase` says, by their
memories once the innermost frame is left when the places of both
modules' functions do the default, or in
full when every call names the same function in both modules; a call's
callee is allowed in its frame; and a tail call's callee is allowed as its
ops are related, the same function from the memories with the caller's
frame left, its arguments given through monotone places, or, with the default
at those places, a black box once the callee's frame is left (#53's stage 3b, the human's ruling on #260; #293).
-/

namespace Koan

open SetM Memory

variable {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem]
  {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d (StateT (Memories Mem unit) SetM)] [TyRefinement d.Ty]

/-- The source at the budget `N` allows the target's path that runs out of
fuel or returns once `F` maps the memories each returns with, as
`MemAllowedBelow` says with the memories compared after `F`. -/
def MemAllowedBelowOut (F : Memories Mem unit → Memories Mem unit) (B : Nat)
    (src : Nat → ExceptT Stuck SetM (Result ((List (DVal d) × Memories Mem unit) × Nat)))
    (N : Nat) : Ev (Except Stuck (Result ((List (DVal d) × Memories Mem unit) × Nat))) → Prop
  | .ok (.ok .fuelExhausted) => (src N).run (.ok (.ok .fuelExhausted)) ∨ SomeUB src
  | .ok (.ok (.ret ((vs', S'), k'))) => (src N).run (.ok (.ok .fuelExhausted)) ∨ SomeUB src ∨
    ∃ vs S k, (src N).run (.ok (.ok (.ret ((vs, S), k)))) ∧ vs ⊑ vs' ∧ F S ⊑ F S' ∧
      B * (k + 1) ≤ k'
  | _ => True

section

variable {F : Memories Mem unit → Memories Mem unit} {B N : Nat}
  {src c : Nat → ExceptT Stuck SetM (Result ((List (DVal d) × Memories Mem unit) × Nat))}
  {e : Ev (Except Stuck (Result ((List (DVal d) × Memories Mem unit) × Nat)))}

omit [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d (StateT (Memories Mem unit) SetM)] in
/-- UB at some budget allows every path. -/
theorem MemAllowedBelowOut.of_someUB (h : SomeUB src) : ∀ e, MemAllowedBelowOut F B src N e
  | .ok (.ok .fuelExhausted) => .inr h
  | .ok (.ok (.ret ((_, _), _))) => .inr (.inl h)
  | .ub _ | .ok (.error _) => trivial

omit [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d (StateT (Memories Mem unit) SetM)] in
/-- Running out of fuel at `N` allows every path. -/
theorem MemAllowedBelowOut.of_exhausted (h : (src N).run (.ok (.ok .fuelExhausted))) :
    ∀ e, MemAllowedBelowOut F B src N e
  | .ok (.ok .fuelExhausted) => .inl h
  | .ok (.ok (.ret ((_, _), _))) => .inl h
  | .ub _ | .ok (.error _) => trivial

omit [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d (StateT (Memories Mem unit) SetM)] in
/-- A path that hits UB or is stuck is allowed by every source. -/
theorem MemAllowedBelowOut.of_not (h : ¬ (Ev.NotStuck e ∧ ∀ r, e ≠ .ub r)) :
    MemAllowedBelowOut F B src N e := by
  match e with
  | .ub _ | .ok (.error _) => trivial
  | .ok (.ok .fuelExhausted) | .ok (.ok (.ret ((_, _), _))) =>
    exact (h ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩).elim

omit [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d (StateT (Memories Mem unit) SetM)] in
/-- A path allowed by the rest of a run at the budget `N` is allowed by the
whole at `N'`, when every way that the rest ends at `N` is a way that the
whole ends at `N'`, and UB of the rest at some budget is UB of the whole at
some budget. -/
theorem MemAllowedBelowOut.of_step {N' : Nat}
    (hstep : ∀ x, Ev.NotStuck x → (c N).run x → (src N').run x)
    (hub : SomeUB c → SomeUB src) :
    MemAllowedBelowOut F B c N e → MemAllowedBelowOut F B src N' e := by
  match e with
  | .ub _ | .ok (.error _) => exact fun _ => trivial
  | .ok (.ok .fuelExhausted) =>
    rintro (h | h)
    · exact .inl (hstep _ (fun _ h => nomatch h) h)
    · exact .inr (hub h)
  | .ok (.ok (.ret ((_, _), _))) =>
    rintro (h | h | ⟨vs, S, k, h, hv, hS, hk⟩)
    · exact .inl (hstep _ (fun _ h => nomatch h) h)
    · exact .inr (.inl (hub h))
    · exact .inr (.inr ⟨vs, S, k, hstep (.ok (.ok (.ret ((vs, S), k)))) (fun _ h => nomatch h) h,
        hv, hS, hk⟩)

omit [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d (StateT (Memories Mem unit) SetM)] in
/-- With the identity, a source allows a path below once the memories are
mapped exactly when it allows it below. -/
theorem MemAllowedBelowOut.id_iff : MemAllowedBelowOut id B src N e ↔ MemAllowedBelow B src N e := by
  match e with
  | .ok (.ok (.ret ((_, _), _))) =>
    constructor
    · rintro (h | h | ⟨vs, S, k, h, hv, hS, hk⟩)
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨(vs, S), k, h, ⟨hv, hS⟩, hk⟩)
    · rintro (h | h | ⟨⟨vs, S⟩, k, h, hvS, hk⟩)
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨vs, S, k, h, hvS.1, hvS.2, hk⟩)
  | .ok (.ok .fuelExhausted) | .ub _ | .ok (.error _) => exact Iff.rfl

omit [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d (StateT (Memories Mem unit) SetM)] in
/-- A source allows a path below once the memories are mapped by `F` when
the source so mapped allows the mapped path below. -/
theorem MemAllowedBelowOut.of_map
    (h : MemAllowedBelow B (fun N => Result.mapVal (outMem F) <$> src N) N (Ev.outMem F e)) :
    MemAllowedBelowOut F B src N e := by
  have ub : SomeUB (fun N => Result.mapVal (outMem F) <$> src N) → SomeUB src :=
    fun ⟨N, r, hN⟩ => ⟨N, r, by
      rcases (SetM.run_map _ _ _).1 hN with ⟨_, _, he⟩ | ⟨_, _, he⟩ | ⟨_, hu, he⟩
      · cases he
      · cases he
      · cases he
        exact hu⟩
  have exh : (Result.mapVal (outMem F) <$> src N).run (.ok (.ok .fuelExhausted)) →
      (src N).run (.ok (.ok .fuelExhausted)) := fun hx => by
    rcases (SetM.run_map _ _ _).1 hx with ⟨r, hr, he⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩
    · match r, hr, he with
      | .fuelExhausted, hr, _ => exact hr
      | .ret _, _, he => cases he
    · cases he
    · cases he
  match e, h with
  | .ok (.ok .fuelExhausted), .inl hx => exact .inl (exh hx)
  | .ok (.ok .fuelExhausted), .inr hu => exact .inr (ub hu)
  | .ok (.ok (.ret ((_, _), _))), .inl hx => exact .inl (exh hx)
  | .ok (.ok (.ret ((_, _), _))), .inr (.inl hu) => exact .inr (.inl (ub hu))
  | .ok (.ok (.ret ((_, _), _))), .inr (.inr ⟨a, k, hN, ha, hk⟩) =>
    rcases (SetM.run_map _ _ _).1 hN with ⟨r, hr, he⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩
    · match r, hr, he with
      | .ret ((vs, S), _), hr, he =>
        cases he
        exact .inr (.inr ⟨vs, S, k, hr, ha.1, ha.2, hk⟩)
    · cases he
    · cases he
  | .ub _, _ | .ok (.error _), _ => trivial

omit [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d (StateT (Memories Mem unit) SetM)] in
/-- A source that allows a path below once the memories are mapped by `F`,
so mapped, allows the mapped path below. -/
theorem MemAllowedBelowOut.to_map (h : MemAllowedBelowOut F B src N e) :
    MemAllowedBelow B (fun N => Result.mapVal (outMem F) <$> src N) N (Ev.outMem F e) := by
  have ub : SomeUB src → SomeUB (fun N => Result.mapVal (outMem F) <$> src N) :=
    fun ⟨N, r, hN⟩ => ⟨N, r, (SetM.run_map _ _ _).2 (.inr (.inr ⟨r, hN, rfl⟩))⟩
  have exh : (src N).run (.ok (.ok .fuelExhausted)) →
      (Result.mapVal (outMem F) <$> src N).run (.ok (.ok .fuelExhausted)) :=
    fun hx => (SetM.run_map _ _ _).2 (.inl ⟨_, hx, rfl⟩)
  match e, h with
  | .ok (.ok .fuelExhausted), .inl hx => exact .inl (exh hx)
  | .ok (.ok .fuelExhausted), .inr hu => exact .inr (ub hu)
  | .ok (.ok (.ret ((_, _), _))), .inl hx => exact .inl (exh hx)
  | .ok (.ok (.ret ((_, _), _))), .inr (.inl hu) => exact .inr (.inl (ub hu))
  | .ok (.ok (.ret ((_, _), _))), .inr (.inr ⟨vs, S, k, hN, hv, hS, hk⟩) =>
    exact .inr (.inr ⟨(vs, F S), k, (SetM.run_map _ _ _).2 (.inl ⟨_, hN, rfl⟩), ⟨hv, hS⟩, hk⟩)
  | .ub _, _ | .ok (.error _), _ => trivial

omit [DecidableEq Mem] [TyRefinement d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d (StateT (Memories Mem unit) SetM)] in
/-- Mapping keeps a path that is not stuck and is not UB so. -/
theorem Ev.outMem_goodBelow (hne : Ev.NotStuck e) (hub : ∀ r, e ≠ .ub r) :
    Ev.NotStuck (Ev.outMem F e) ∧ ∀ r, Ev.outMem F e ≠ .ub r := by
  match e with
  | .ok (.ok (.ret ((_, _), _))) => exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | .ok (.ok .fuelExhausted) => exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | .ub r => exact absurd rfl (hub r)
  | .ok (.error st) => exact absurd rfl (hne st)

end

/-- A path of a call of `g` in the target that runs out of fuel or returns
is allowed at `N₀` by the call in the source, when its body's is once the
memories are related as `F` says, as `Func.memCall_allowedOut` says of a
return or UB. -/
theorem Func.memCall_allowedBelowOut {M M' : Module d} {F : Memories Mem unit → Memories Mem unit}
    {g : Func d} (hF : (F = Memories.exit ∧ g.HooksDefaultAt (StateT (Memories Mem unit) SetM)) ∨ F = id)
    (hh : HooksStateMonotone (Memories Mem unit) d)
    {n B N₀ : Nat} {body : List (Operation d)} {args args' : List (DVal d)}
    (hr : args ⊑ args') {genv genv' : Env d} (hen : g.enter args = .ok (body, genv))
    (hen' : g.enter args' = .ok (body, genv')) (henv : genv.IsRefinedBy genv')
    {S S' : Memories Mem unit} (hS : S ⊑ S')
    (h : ∀ env env' : Env d, env.IsRefinedBy env' → ∀ T T' : Memories Mem unit, T ⊑ T' →
      ∀ e₀, (Func.memOps M' n g env' body T').run e₀ →
        MemAllowedBelowOut F B (fun N => Func.memOps M N g env body T) N₀ e₀)
    {e' : Ev (Except Stuck (Result ((List (DVal d) × Memories Mem unit) × Nat)))}
    (he' : (Func.memCall M' n g args' body S').run e') :
    MemAllowedBelow B (fun N => Func.memCall M N g args body S) N₀ e' := by
  rcases hF with ⟨rfl, hd⟩ | rfl
  · rw [Func.memCall_eq_default hd M' n hen' S'] at he'
    obtain ⟨e₀, he₀, rfl⟩ := run_outMem_inv (F := Memories.exit) he'
    have hsrc : (fun N => Func.memCall M N g args body S) =
        fun N => Result.mapVal (outMem Memories.exit) <$> Func.memOps M N g genv body S.enter :=
      funext fun N => Func.memCall_eq_default hd M N hen S
    rw [hsrc]
    exact (h genv genv' henv _ _ hS.enter e₀ he₀).to_map
  · exact Func.memCall_allowedBelow hh hr hS
      (fun env env' he T T' hT e₀ he₀ =>
        MemAllowedBelowOut.id_iff.1 (h env env' he T T' hT e₀ he₀)) he'

/-- A path of a tail call in the target that runs out of fuel or returns
is allowed below by the source's tail call once the memories are related
as `F` says, when the places are monotone with memory and its callee's ops
allow below, from any environment and memories that refine others. -/
theorem Func.memTail_allowedBelowOut (hh : HooksStateMonotone (Memories Mem unit) d)
    {M M' : Module d} {F : Memories Mem unit → Memories Mem unit} {B N₀ n : Nat} {g : Func d}
    {body : List (Operation d)} {args args' : List (DVal d)} (hr : args ⊑ args')
    {S S' : Memories Mem unit} (hS : S ⊑ S')
    (h : ∀ env env' : Env d, env.IsRefinedBy env' → ∀ T T' : Memories Mem unit, T ⊑ T' →
      ∀ e₀, (Func.memOps M' n g env' body T').run e₀ →
        MemAllowedBelowOut F B (fun N => Func.memOps M N g env body T) N₀ e₀)
    {e' : Ev (Except Stuck (Result ((List (DVal d) × Memories Mem unit) × Nat)))}
    (he' : (Func.memTail M' n g args' body S').run e') :
    MemAllowedBelowOut F B (fun N => Func.memTail M N g args body S) N₀ e' := by
  rcases Func.memTail_iff.1 he' with ⟨_, -, rfl⟩ | ⟨a', S₂', he₁', hb'⟩
  · exact trivial
  rcases (hh.enterArgs _ hr).of_ok hS.exit.enter he₁' with ⟨r, he₁⟩ | ⟨a, S₂, he₁, ha, hS₂⟩
  · exact MemAllowedBelowOut.of_someUB ⟨0, r, Func.memTail_iff.2 (.inl ⟨r, he₁, rfl⟩)⟩ _
  exact MemAllowedBelowOut.of_step (fun _ _ hx => Func.memTail_iff.2 (.inr ⟨a, S₂, he₁, hx⟩))
    (fun ⟨N, r, hN⟩ => ⟨N, r, Func.memTail_iff.2 (.inr ⟨a, S₂, he₁, hN⟩)⟩)
    (h _ _ (Env.isRefinedBy_bindParams g ha) _ _ hS₂ _ hb')

/-- A path of a call's callee in the target, in its frame, that runs out of
fuel or returns is allowed at `N₀` by the source's callee in its frame,
when the callee's body is allowed by the induction `ih` once the memories
are related as `F` says: the same function, or a black box whose target's
runs are bounded by `bound`. -/
theorem MemCallsRefined.callee_allowedBelow {M M' : Module d} {bound : Nat}
    {F : Memories Mem unit → Memories Mem unit} (hF : MemTailCase Mem unit M M' F)
    (hc : MemCallsRefined Mem unit M M') (hbnd : MemCallsBounded Mem unit M M' bound)
    (hmono : ∀ g ∈ M.funcs, g.MemOpsMonotone Mem unit) (hh : HooksStateMonotone (Memories Mem unit) d)
    {s : Name} {g₀ : Func d} (hg' : M'.func? s = some g₀) {ts : List d.Ty}
    {args args' : HVector toType ts} (hr : args.Forall₂ TyRefinement.IsRefinedBy args')
    {S S' : Memories Mem unit} (hS : S ⊑ S') {p' : List (Operation d) × Env d}
    (hen' : g₀.enter args'.toDVals = .ok p') {n N₀ : Nat}
    (hn : bound + (bound + 1) * (N₀ + 1) ≤ n)
    (ih : g₀.MemOpsMonotone Mem unit → MemMonotoneOps Mem unit p'.1 → ∀ (env env' : Env d),
      env.IsRefinedBy env' → ∀ (T T' : Memories Mem unit), T ⊑ T' →
      ∀ e', (Func.memOps M' n g₀ env' p'.1 T').run e' →
        MemAllowedBelowOut F (bound + 1) (fun N => Func.memOps M N g₀ env p'.1 T) N₀ e')
    {e' : Ev (Except Stuck (Result ((List (DVal d) × Memories Mem unit) × Nat)))}
    (he' : (Func.memCall M' n g₀ args'.toDVals p'.1 S').run e')
    (hne : Ev.NotStuck e') (hub : ∀ r, e' ≠ .ub r) :
    ∃ g p, M.func? s = some g ∧ g.enter args.toDVals = .ok p ∧
      MemAllowedBelow (bound + 1) (fun N => Func.memCall M N g args.toDVals p.1 S) N₀ e' := by
  by_cases hsame : M'.func? s = M.func? s
  · obtain ⟨genv, hen, hgenv⟩ := Func.enter_isRefinedBy (HVector.toDVals_isRefinedBy hr) hen'
    have hg : M.func? s = some g₀ := hsame ▸ hg'
    have hf := hmono g₀ (List.mem_of_find?_eq_some hg)
    exact ⟨g₀, (p'.1, genv), hg, hen, Func.memCall_allowedBelowOut
      (hF.imp (fun h => ⟨h.1, h.2.2.func hg'⟩) (·.1)) hh
      (HVector.toDVals_isRefinedBy hr) hen hen' hgenv hS (ih hf (hf.enter hen')) he'⟩
  rcases hc.1 s with h | ⟨g, g', hg, hg'', bb⟩
  · exact absurd h hsame
  have hbdd := hbnd s g₀ hg' hsame
  rw [hg''] at hg'
  cases hg'
  obtain ⟨p, hen, hm⟩ := bb.allowedBelow hbdd hr hS hn hen' he' hne hub
  exact ⟨g, p, hg, hen, hm⟩

/-- A path of a tail call's callee in the target that runs out of fuel or
returns, at a large enough budget, is allowed by the source's callee at
`N₀`, once the memories are related as `F` says, from memories of which the
target's refine the source's: its ops, from the memories with the caller's
frame left and a fresh one entered, which keeps refinement; or, with the
default hooks at the places of both modules' functions, a black box once
the callee's frame is left. -/
theorem MemCallsRefined.tail_callee_allowedBelow {M M' : Module d} {bound : Nat}
    {F : Memories Mem unit → Memories Mem unit} (hF : MemTailCase Mem unit M M' F)
    (hc : MemCallsRefined Mem unit M M') (hbnd : MemCallsBounded Mem unit M M' bound)
    (hmono : ∀ g ∈ M.funcs, g.MemOpsMonotone Mem unit)
    (hh : HooksStateMonotone (Memories Mem unit) d)
    {s : Name} {g₀ : Func d} (hg' : M'.func? s = some g₀) {ts : List d.Ty}
    {args args' : HVector toType ts} (hr : args.Forall₂ TyRefinement.IsRefinedBy args')
    {S S' : Memories Mem unit} (hS : S ⊑ S') {p' : List (Operation d) × Env d}
    (hen' : g₀.enter args'.toDVals = .ok p') {n N₀ : Nat}
    (hn : bound + (bound + 1) * (N₀ + 1) ≤ n)
    (ih : g₀.MemOpsMonotone Mem unit → MemMonotoneOps Mem unit p'.1 → ∀ (env env' : Env d),
      env.IsRefinedBy env' → ∀ (T T' : Memories Mem unit), T ⊑ T' →
      ∀ e', (Func.memOps M' n g₀ env' p'.1 T').run e' →
        MemAllowedBelowOut F (bound + 1) (fun N => Func.memOps M N g₀ env p'.1 T) N₀ e')
    {e' : Ev (Except Stuck (Result ((List (DVal d) × Memories Mem unit) × Nat)))}
    (he' : (Func.memTail M' n g₀ args'.toDVals p'.1 S').run e')
    (hne : Ev.NotStuck e') (hub : ∀ r, e' ≠ .ub r) :
    ∃ g p, M.func? s = some g ∧ g.enter args.toDVals = .ok p ∧
      MemAllowedBelowOut F (bound + 1) (fun N => Func.memTail M N g args.toDVals p.1 S) N₀ e' := by
  by_cases hsame : M'.func? s = M.func? s
  · obtain ⟨genv, hen, -⟩ := Func.enter_isRefinedBy (HVector.toDVals_isRefinedBy hr) hen'
    have hg : M.func? s = some g₀ := hsame ▸ hg'
    have hf := hmono g₀ (List.mem_of_find?_eq_some hg)
    exact ⟨g₀, (p'.1, genv), hg, hen, Func.memTail_allowedBelowOut hh
      (HVector.toDVals_isRefinedBy hr) hS (ih hf (hf.enter hen')) he'⟩
  rcases hc.1 s with h | ⟨g, g', hg, hg'', bb⟩
  · exact absurd h hsame
  rcases hF with ⟨rfl, hd⟩ | ⟨rfl, hall⟩
  case inr => exact absurd (hall s).symm hsame
  have hbdd := hbnd s g₀ hg' hsame
  rw [hg''] at hg'
  cases hg'
  have hcall : (Func.memCall M' n g₀ args'.toDVals p'.1 S'.exit).run (Ev.outMem Memories.exit e') := by
    rw [Func.memCall_eq_tail (hd.2.func hg'') M' n hen' S']
    exact run_outMem he'
  obtain ⟨hne₀, hub₀⟩ := Ev.outMem_goodBelow (F := Memories.exit) hne hub
  obtain ⟨⟨body, genv⟩, hen, hm⟩ := bb.allowedBelow hbdd hr hS.exit hn hen' hcall hne₀ hub₀
  refine ⟨g, (body, genv), hg, hen, MemAllowedBelowOut.of_map ?_⟩
  have hsrc : (fun N => Result.mapVal (outMem Memories.exit) <$>
      Func.memTail M N g args.toDVals body S) =
      fun N => Func.memCall M N g args.toDVals body S.exit :=
    funext fun N => (Func.memCall_eq_tail (hd.1.func hg) M N hen S).symm
  rw [hsrc]
  exact hm

end Koan
