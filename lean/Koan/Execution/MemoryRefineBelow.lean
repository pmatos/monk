import Koan.Execution.MemoryRefineDown
import Koan.Execution.MemoryTailRefine

/-!
# Every return and run out of fuel of the target with memory, allowed below

The section on divergence of the target with memory says how a path of a
callee in the target that runs out of fuel or returns, at a large enough
budget, is allowed by the source's callee at a smaller one. This section
says it of a whole run of ops with memory, calls and tail calls included,
by strong induction on the target's budget, for every function at once and
from every memories. A tail call's callee is allowed as a call's callee is,
from the memories with the caller's frame left, with an empty frame
entered on each return (ADR-2026-11-09-1553).
-/

namespace Koan

open SetM Memory

/-- A path of a run whose returns are mapped by `F`, which runs out of fuel
or returns, comes from such a path of the run; a source that allows that
path below, mapped by `F`, allows the mapped one, when `F` keeps
refinement. -/
theorem MemAllowedBelow.map_run {α β : Type} [HRefinement α α] [HRefinement β β] {F : α → β}
    (hF : ∀ a a' : α, a ⊑ a' → F a ⊑ F a') {X' : ExceptT Stuck SetM (Result (α × Nat))}
    {e' : Ev (Except Stuck (Result (β × Nat)))} (he' : (Result.mapVal F <$> X').run e')
    (hne : Ev.NotStuck e') (hub : ∀ r, e' ≠ .ub r) :
    ∃ e₀, X'.run e₀ ∧ Ev.NotStuck e₀ ∧ (∀ r, e₀ ≠ .ub r) ∧
      ∀ (B N₀ : Nat) (src : Nat → ExceptT Stuck SetM (Result (α × Nat))),
        MemAllowedBelow B src N₀ e₀ →
          MemAllowedBelow B (fun N => Result.mapVal F <$> src N) N₀ e' := by
  have ub : ∀ src : Nat → ExceptT Stuck SetM (Result (α × Nat)),
      SomeUB src → SomeUB (fun N => Result.mapVal F <$> src N) := fun _ ⟨N, r, h⟩ =>
    ⟨N, r, (SetM.run_map _ _ _).2 (.inr (.inr ⟨r, h, rfl⟩))⟩
  have map : ∀ {src : Nat → ExceptT Stuck SetM (Result (α × Nat))} {N : Nat} {x},
      (src N).run (.ok (.ok x)) →
        (Result.mapVal F <$> src N).run (.ok (.ok (Result.mapVal F x))) :=
    fun hx => (SetM.run_map _ _ _).2 (.inl ⟨_, hx, rfl⟩)
  rcases (SetM.run_map _ _ _).1 he' with ⟨r, hr, rfl⟩ | ⟨st, _, rfl⟩ | ⟨r, hr, rfl⟩
  · refine ⟨_, hr, (fun _ h => nomatch h), (fun _ h => nomatch h), fun B N₀ src => ?_⟩
    match r with
    | .fuelExhausted =>
      rintro (hx | hu)
      · exact .inl (map hx)
      · exact .inr (ub src hu)
    | .ret (a', k') =>
      rintro (hx | hu | ⟨a, k, hx, hle, hk⟩)
      · exact .inl (map hx)
      · exact .inr (.inl (ub src hu))
      · exact .inr (.inr ⟨F a, k, map hx, hF _ _ hle, hk⟩)
  · exact absurd rfl (hne st)
  · exact absurd rfl (hub r)

variable {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem]
  {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d (StateT (Memories Mem unit) SetM)] [TyRefinement d.Ty]

/-- A path of a tail call's callee in the target that runs out of fuel or
returns, at a large enough budget, is allowed by the source's callee at
`N₀`, from memories of which the target's refine the source's: its ops,
from the memories with the caller's frame left and a fresh one entered,
with an empty frame entered on each return, which keeps refinement. A tail
call does not run the hooks yet (#53), so a tail call of a black box asks
for the default hooks, as `MemCallsRefined.tail_callee_allowed` does. -/
theorem MemCallsRefined.tail_callee_allowedBelow {M M' : Module d} {bound : Nat}
    (hc : MemCallsRefined Mem unit M M') (hbnd : MemCallsBounded Mem unit M M' bound)
    (hmono : ∀ g ∈ M.funcs, g.MemOpsMonotone Mem unit)
    (hd : HooksDefault d (StateT (Memories Mem unit) SetM) ∨ ∀ s, M.func? s = M'.func? s)
    {s : Name} {g₀ : Func d} (hg' : M'.func? s = some g₀) {ts : List d.Ty}
    {args args' : HVector toType ts} (hr : args.Forall₂ TyRefinement.IsRefinedBy args')
    {S S' : Memories Mem unit} (hS : S ⊑ S') {p' : List (Operation d) × Env d}
    (hen' : g₀.enter args'.toDVals = .ok p') {n N₀ : Nat}
    (hn : bound + (bound + 1) * (N₀ + 1) ≤ n)
    (ih : g₀.MemOpsMonotone Mem unit → MemMonotoneOps Mem unit p'.1 → ∀ (env env' : Env d),
      env.IsRefinedBy env' → ∀ (T T' : Memories Mem unit), T ⊑ T' →
      ∀ e', (Func.memOps M' n g₀ env' p'.1 T').run e' →
        MemAllowedBelow (bound + 1) (fun N => Func.memOps M N g₀ env p'.1 T) N₀ e')
    {e' : Ev (Except Stuck (Result ((List (DVal d) × Memories Mem unit) × Nat)))}
    (he' : (Func.memTail M' n g₀ p'.2 p'.1 S').run e')
    (hne : Ev.NotStuck e') (hub : ∀ r, e' ≠ .ub r) :
    ∃ g p, M.func? s = some g ∧ g.enter args.toDVals = .ok p ∧
      MemAllowedBelow (bound + 1) (fun N => Func.memTail M N g p.2 p.1 S) N₀ e' := by
  by_cases hsame : M'.func? s = M.func? s
  · obtain ⟨genv, hen, hgenv⟩ := Func.enter_isRefinedBy (HVector.toDVals_isRefinedBy hr) hen'
    have hg : M.func? s = some g₀ := hsame ▸ hg'
    have hf := hmono g₀ (List.mem_of_find?_eq_some hg)
    rw [Func.memTail_eq] at he'
    obtain ⟨e₀, he₀, -, -, himp⟩ :=
      MemAllowedBelow.map_run
        (F := fun p : List (DVal d) × Memories Mem unit => (p.1, p.2.exit.enter))
        (fun a a' (h : a ⊑ a') =>
          show (a.1, a.2.exit.enter) ⊑ (a'.1, a'.2.exit.enter) from ⟨h.1, h.2.exit.enter⟩)
        he' hne hub
    refine ⟨g₀, (p'.1, genv), hg, hen, ?_⟩
    simpa only [Func.memTail_eq] using
      himp _ _ _ (ih hf (hf.enter hen') genv p'.2 hgenv _ _ hS.exit.enter e₀ he₀)
  rcases hc.1 s with h | ⟨g, g', hg, hg'', bb⟩
  · exact absurd h hsame
  rcases hd with hd | hall
  case inr => exact absurd (hall s).symm hsame
  have hbdd := hbnd s g₀ hg' hsame
  rw [hg''] at hg'
  cases hg'
  rw [Func.memTail_eq_call hd M' n hen'] at he'
  obtain ⟨e₀, he₀, hne₀, hub₀, himp⟩ :=
    MemAllowedBelow.map_run (F := fun p : List (DVal d) × Memories Mem unit => (p.1, p.2.enter))
      (fun a a' (h : a ⊑ a') =>
        show (a.1, a.2.enter) ⊑ (a'.1, a'.2.enter) from ⟨h.1, h.2.enter⟩) he' hne hub
  obtain ⟨⟨body, genv⟩, hen, hm⟩ := bb.allowedBelow hbdd hr hS.exit hn hen' he₀ hne₀ hub₀
  refine ⟨g, (body, genv), hg, hen, ?_⟩
  have hsrc : (fun N => Func.memTail M N g genv body S) =
      fun N => Result.mapVal (fun p : List (DVal d) × Memories Mem unit => (p.1, p.2.enter)) <$>
        Func.memCall M N g args.toDVals body S.exit :=
    funext fun N => Func.memTail_eq_call hd M N hen S
  rw [hsrc]
  exact himp _ _ _ hm

/-- Every path of the target's run of ops with memory that runs out of
fuel or returns, at a budget of at least `(bound + 1) * (N + 1)`, is allowed
by the source's run at `N`, from environments and memories of which the
target's refine the source's, when every call names the same function in
both modules or a black box whose target's runs are bounded by `bound`, and
every terminator and every op with no callee is monotone with memory, among
the ops of the source module's functions, of the function `f` that runs,
and of the ops `os` it runs. -/
theorem Func.memOps_allowedBelow {M M' : Module d}
    (hmono : ∀ g ∈ M.funcs, g.MemOpsMonotone Mem unit) (hh : HooksStateMonotone (Memories Mem unit) d)
    (hd : HooksDefault d (StateT (Memories Mem unit) SetM) ∨ ∀ s, M.func? s = M'.func? s)
    {bound : Nat}
    (hcalls : MemCallsRefined Mem unit M M') (hbnd : MemCallsBounded Mem unit M M' bound)
    (n : Nat) :
    ∀ (f : Func d) (env env' : Env d) (os : List (Operation d)) (S S' : Memories Mem unit)
      (N : Nat), f.MemOpsMonotone Mem unit → MemMonotoneOps Mem unit os → env.IsRefinedBy env' →
      S ⊑ S' → (bound + 1) * (N + 1) ≤ n →
      ∀ e', (Func.memOps M' n f env' os S').run e' →
        MemAllowedBelow (bound + 1) (fun N => Func.memOps M N f env os S) N e' := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro f env env' os S S' N hf hops henv hS hN e' he'
    by_cases hgood : Ev.NotStuck e' ∧ ∀ r, e' ≠ .ub r
    case neg => exact MemAllowedBelow.of_not hgood
    obtain ⟨hne, hnub⟩ := hgood
    have hpos : 0 < (bound + 1) * (N + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have hub : ∀ {N : Nat} {r : String} {o : Operation d} {os : List (Operation d)},
        Func.MemStepPath M N f env o os S (.ub r) →
        (Func.memOps M (N + 1) f env (o :: os) S).run (.ub r) :=
      fun {_ r _ _} h => (Func.memStepPath_iff (e := .ub r) (fun _ h => nomatch h)).2 h
    match n, os, N, hops, he' with
    | 0, _, _, _, _ => omega
    | _ + 1, _, 0, _, _ => exact MemAllowedBelow.of_exhausted (Func.run_memOps_zero.2 rfl) _
    | n + 1, [], _ + 1, _, he' => exact absurd he' (Func.run_memOps_nil hne)
    | n + 1, o :: os, N₀ + 1, hops, he' =>
      have hb : bound + (bound + 1) * (N₀ + 1) ≤ n := by rw [Nat.mul_succ] at hN; omega
      have hb' : (bound + 1) * (N₀ + 1) ≤ n := by omega
      have ihn := ih n (Nat.lt_succ_self n)
      have hmo := hops o List.mem_cons_self
      have hops' : MemMonotoneOps Mem unit os := fun o' h => hops o' (List.mem_cons_of_mem _ h)
      have step : ∀ {c : Nat → ExceptT Stuck SetM
            (Result ((List (DVal d) × Memories Mem unit) × Nat))},
          (∀ N x, Ev.NotStuck x → (c N).run x → Func.MemStepPath M N f env o os S x) →
          MemAllowedBelow (bound + 1) c N₀ e' →
          MemAllowedBelow (bound + 1) (fun N => Func.memOps M N f env (o :: os) S) (N₀ + 1) e' :=
        fun hcp => MemAllowedBelow.of_step
          (fun x hx h => (Func.memStepPath_iff hx).2 (hcp _ x hx h))
          (fun ⟨N, r, h⟩ => ⟨N + 1, r, hub (hcp N _ (fun _ h => nomatch h) h)⟩)
      cases (Func.memStepPath_iff hne).1 he' with
      | exitUB _ _ _ _ _ => exact absurd rfl (hnub _)
      | denoteUB _ _ _ _ _ => exact absurd rfl (hnub _)
      | callUB _ _ _ _ _ _ _ => exact absurd rfl (hnub _)
      | extUB _ _ _ _ _ _ => exact absurd rfl (hnub _)
      | pickUB _ _ _ _ _ => exact absurd rfl (hnub _)
      | tailPickUB _ _ _ _ _ _ => exact absurd rfl (hnub _)
      | tailPickExh _ _ _ _ _ _ hn =>
        have : 0 < (bound + 1) * (N₀ + 1) := Nat.mul_pos (by omega) (by omega)
        omega
      | @tail _ _ _ _ n' _ _ _ _ _ hreg hargs' hT hos ht hg' hgr' hen' hx =>
        obtain ⟨args, hargs, hr⟩ := henv.operands hargs'
        obtain ⟨cargs, S₁, ht₀, hcr, hS₁⟩ | ⟨hpc, r, hpu⟩ :=
          ht.source hr hS hcalls.tailCallable hmo.2
        case inr =>
          exact MemAllowedBelow.of_someUB
            ⟨_, r, hub (.tailPickUB (n := 0) hreg hargs hT hos hpc hpu)⟩ _
        rcases Nat.lt_or_ge N₀ (n - n') with hlt | hle
        · obtain ⟨hpc, hs⟩ := ht₀.picked_of_lt (by omega)
          have := ht.le
          exact MemAllowedBelow.of_exhausted ((Func.memStepPath_iff (e := .ok (.ok .fuelExhausted))
            (fun _ h => nomatch h)).2 (.tailPickExh hreg hargs hT hos hpc hs (by omega))) _
        have hts := ht₀.at (N₀ - (n - n'))
        rw [Nat.sub_add_cancel hle] at hts
        have hbc := callee_budget ht.le hle hb
        obtain ⟨g, p, hg, hen, hm⟩ := hcalls.tail_callee_allowedBelow hbnd hmono hd hg' hcr hS₁
          (p' := (_, _)) hen' hbc (fun hgm hbm env env' h T T' hT e' he' =>
            ih _ (Nat.lt_succ_of_le ht.le.1) _ env env' _ T T' _ hgm hbm h hT (by omega) e' he')
          hx hne hnub
        have hgr := (hcalls.results hg hg').symm.trans hgr'
        exact MemAllowedBelow.of_step
          (fun x hx h => (Func.memStepPath_iff hx).2 (.tail hreg hargs hT hos hts hg hgr hen h))
          (fun ⟨N, r, h⟩ => ⟨_, r, hub (.tail hreg hargs hT hos (ht₀.at N) hg hgr hen h)⟩) hm
      | ret hreg hargs' hT hos hx hs hc =>
        obtain ⟨args, hargs, hr⟩ := henv.operands hargs'
        obtain ⟨e₀, he₀, hle⟩ := (hmo.1 (.inl hT) args _ hr).2 hT S S' hS _ hx
        match e₀, he₀, hle with
        | .ub r, he₀, _ =>
          exact MemAllowedBelow.of_someUB ⟨1, r, hub (.exitUB hreg hargs hT hos he₀ hc)⟩ _
        | .ok (_, S₁), he₀, ⟨rfl, hS₁⟩ =>
          exact .inr (.inr ⟨_, N₀,
            (Func.memStepPath_iff (e := .ok (.ok (.ret ((args.toDVals, S₁), N₀))))
              (fun _ h => nomatch h)).2 (.ret hreg hargs hT hos he₀ hs hc),
            ⟨HVector.toDVals_isRefinedBy hr, hS₁⟩, hb'⟩)
      | goto hreg hargs' hT hos hx hj he hc =>
        obtain ⟨args, hargs, hr⟩ := henv.operands hargs'
        obtain ⟨e₀, he₀, hle⟩ := (hmo.1 (.inl hT) args _ hr).2 hT S S' hS _ hx
        match e₀, he₀, hle with
        | .ub r, he₀, _ =>
          exact MemAllowedBelow.of_someUB ⟨1, r, hub (.exitUB hreg hargs hT hos he₀ hc)⟩ _
        | .ok (_, S₁), he₀, ⟨rfl, hS₁⟩ =>
          obtain ⟨env₁, hj₁, henv₁⟩ := henv.jump hj
          exact step (fun N x _ h => .goto hreg hargs hT hos he₀ hj₁ h hc)
            (ihn _ _ _ _ _ _ _ hf (hf.jump hj) henv₁ hS₁ hb' _ he)
      | denote hreg hargs' hT hc hx hlen' he =>
        obtain ⟨args, hargs, hr⟩ := henv.operands hargs'
        obtain ⟨e₀, he₀, hle⟩ := (hmo.1 (.inr hc) args _ hr).1 hT S S' hS _ hx
        match e₀, he₀, hle with
        | .ub r, he₀, _ =>
          exact MemAllowedBelow.of_someUB ⟨1, r, hub (.denoteUB hreg hargs hT hc he₀)⟩ _
        | .ok (rs, S₁), he₀, ⟨hrs, hS₁⟩ =>
          have hvs := HVector.toDVals_isRefinedBy hrs
          have hlen := hlen'.trans (DVals.length_eq_of_isRefinedBy hvs).symm
          exact step (fun N x _ h => .denote hreg hargs hT hc he₀ hlen h)
            (ihn _ _ _ _ _ _ _ hf hops' (henv.zip_append _ hvs) hS₁ hb' _ he)
      | @callExh _ _ _ _ n' _ _ _ _ hreg hargs' hT hc' hg' hen' hx =>
        obtain ⟨args, hargs, hr⟩ := henv.operands hargs'
        obtain ⟨cargs, S₁, hc, hcr, hS₁⟩ | ⟨hpc, r, hpu⟩ := hc'.source hr hS hcalls.2.2 hmo.2
        case inr =>
          exact MemAllowedBelow.of_someUB ⟨_, r, hub (.pickUB (n := 0) hreg hargs hT hpc hpu)⟩ _
        rcases Nat.lt_or_ge N₀ (n - n') with hlt | hle
        · obtain ⟨hpc, hs⟩ := hc.picked_of_lt (by omega)
          have := hc'.le
          exact MemAllowedBelow.of_exhausted ((Func.memStepPath_iff (e := .ok (.ok .fuelExhausted))
            (fun _ h => nomatch h)).2 (.pickExh hreg hargs hT hpc hs (by omega))) _
        have hcs := hc.at (N₀ - (n - n'))
        rw [Nat.sub_add_cancel hle] at hcs
        have hbc := callee_budget hc'.le hle hb
        obtain ⟨g, p, hg, hen, hm⟩ := hcalls.callee_allowedBelow hbnd hmono hh hg' hcr hS₁
          (p' := (_, _)) hen' hbc (fun hgm hbm env env' h T T' hT e' he' =>
            ih _ (Nat.lt_succ_of_le hc'.le.1) _ env env' _ T T' _ hgm hbm h hT (by omega) e' he') hx
          (fun _ h => nomatch h) (fun _ h => nomatch h)
        rcases hm with h | ⟨N, r, h⟩
        · exact MemAllowedBelow.of_exhausted ((Func.memStepPath_iff (e := .ok (.ok .fuelExhausted))
            (fun _ h => nomatch h)).2 (.callExh hreg hargs hT hcs hg hen h)) _
        · exact MemAllowedBelow.of_someUB ⟨_, r, hub (.callUB hreg hargs hT (hc.at N) hg hen h)⟩ _
      | @callRet _ _ _ _ n' _ _ _ _ vs' T' k' _ hreg hargs' hT hc' hg' hen' hx hty' hlen' he =>
        obtain ⟨args, hargs, hr⟩ := henv.operands hargs'
        obtain ⟨cargs, S₁, hc, hcr, hS₁⟩ | ⟨hpc, r, hpu⟩ := hc'.source hr hS hcalls.2.2 hmo.2
        case inr =>
          exact MemAllowedBelow.of_someUB ⟨_, r, hub (.pickUB (n := 0) hreg hargs hT hpc hpu)⟩ _
        rcases Nat.lt_or_ge N₀ (n - n') with hlt | hle
        · obtain ⟨hpc, hs⟩ := hc.picked_of_lt (by omega)
          have := hc'.le
          exact MemAllowedBelow.of_exhausted ((Func.memStepPath_iff (e := .ok (.ok .fuelExhausted))
            (fun _ h => nomatch h)).2 (.pickExh hreg hargs hT hpc hs (by omega))) _
        have hcs := hc.at (N₀ - (n - n'))
        rw [Nat.sub_add_cancel hle] at hcs
        have hbc := callee_budget hc'.le hle hb
        obtain ⟨g, p, hg, hen, hm⟩ := hcalls.callee_allowedBelow hbnd hmono hh hg' hcr hS₁
          (p' := (_, _)) hen' hbc (fun hgm hbm env env' h T T' hT e' he' =>
            ih _ (Nat.lt_succ_of_le hc'.le.1) _ env env' _ T T' _ hgm hbm h hT (by omega) e' he') hx
          (fun _ h => nomatch h) (fun _ h => nomatch h)
        rcases hm with h | ⟨N, r, h⟩ | ⟨⟨vs, T⟩, k, hx₁, ⟨hvs, hT₁⟩, hk⟩
        · exact MemAllowedBelow.of_exhausted ((Func.memStepPath_iff (e := .ok (.ok .fuelExhausted))
            (fun _ h => nomatch h)).2 (.callExh hreg hargs hT hcs hg hen h)) _
        · exact MemAllowedBelow.of_someUB ⟨_, r, hub (.callUB hreg hargs hT (hc.at N) hg hen h)⟩ _
        have hty := (DVals.types_eq_of_isRefinedBy hvs).trans hty'
        have hlen := hlen'.trans (DVals.length_eq_of_isRefinedBy hvs).symm
        have hk'n := Func.memCall_left_le M' _ _ _ _ _ _ _ hx
        have hkN := Func.memCall_left_le M _ _ _ _ _ _ _ hx₁
        rw [Nat.min_eq_left hk'n] at he
        have hm := ih k' (Nat.lt_succ_of_le (Nat.le_trans hk'n hc'.le.1)) _ _ _ _ _ _ k hf hops'
          (henv.zip_append _ hvs) hT₁ hk _ he
        refine MemAllowedBelow.of_step (fun x hx h => (Func.memStepPath_iff hx).2
          (.callRet hreg hargs hT hcs hg hen hx₁ hty hlen (by rwa [Nat.min_eq_left hkN]))) ?_ hm
        rintro ⟨N₂, r, h⟩
        exact ⟨_, r, Func.memCall_cont hreg hargs hT hc hg hen hx₁ hty hlen
          (x := .ub r) (fun _ h => nomatch h) (fun h => nomatch h) h⟩
      | pickExh _ _ _ _ _ hn =>
        have : 0 < (bound + 1) * (N₀ + 1) := Nat.mul_pos (by omega) (by omega)
        omega

end Koan
