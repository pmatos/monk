import Koan.Execution.TraceCut

/-!
# Cutting a traced call through its hooks

A call runs its hooks around its callee's ops: each result gets its slot,
the callee receives its arguments, and on a return the call gives its
results (`Func.TCallPath`). When the hooks show no step, the call's path
with more fuel is cut to one with less as its callee's ops are
(`Func.traceCall_cut`): the hooks before the ops take the same paths in
both runs, from the same traced state; a return of the ops in both runs
gives its results the same way; and when the ops run out of fuel only in
the shorter run, the call does too, before giving its results, after the
fuel that the ops spent on their steps. A tail call runs only the hook
that gives its callee its arguments (`Func.traceTail_cut`). A return of a
call is paced as its ops' is (`Func.traceCall_paced`).
-/

namespace Koan

open Memory

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem] {A : Type}
  [DialectDenote d (TraceM (Step A) (TraceState Mem unit))]
  [DialectExtCall d (TraceM (Step A) (TraceState Mem unit))] {M : Module d} {W : Nat}

/-- A way of ending of the traced layer of marked traces. -/
local notation "End" => TraceEnd (Step A) (TraceState Mem unit) (Except Stuck (Result (List (DVal d) × Nat)))

omit [DecidableEq d.Ty] [DecidableEq Mem] [DialectDenote d (TraceM (Step A) (TraceState Mem unit))]
    [DialectExtCall d (TraceM (Step A) (TraceState Mem unit))] [DialectSignature d] in
/-- A truncated path, after a trace of no step, is truncated after it. -/
theorem TraceEnd.Truncated.after_zero {n : Nat} {os : List (Operation d)} {e : End}
    {t t' : List (Step A)} (h : e.Truncated M W n os t') (ht : Step.ticks t = 0) :
    (e.after t).Truncated M W n os (t ++ t') := by
  obtain ⟨t₀, s₀, rfl, hp, ht₀, hb⟩ := h
  refine ⟨t ++ t₀, s₀, rfl, (List.prefix_append_right_inj t).2 hp, ?_, ?_⟩
  · rw [Step.ticks_append, ht]
    omega
  · rcases hb with rfl | ⟨c, hc, hn⟩
    · exact .inl rfl
    · exact .inr ⟨c, hc, by simp only [Step.ticks_append, ht, Nat.zero_add]; omega⟩

omit [DecidableEq d.Ty] [DialectDenote d (TraceM (Step A) (TraceState Mem unit))]
    [DialectExtCall d (TraceM (Step A) (TraceState Mem unit))] [DialectSignature d] in
/-- A truncated path, its frame left, is truncated. -/
theorem TraceEnd.Truncated.exit {n : Nat} {os : List (Operation d)} {e : End}
    {t : List (Step A)} (h : e.Truncated M W n os t) :
    TraceEnd.Truncated M W n os
      (e.map fun p => (p.1, p.2.1, ({ p.2.2 with mem := p.2.2.mem.exit } : TraceState Mem unit))) t := by
  obtain ⟨t₀, s₀, rfl, hp, ht₀, hb⟩ := h
  exact ⟨t₀, _, rfl, hp, ht₀, hb⟩

omit [DecidableEq d.Ty] [DecidableEq Mem] [DialectDenote d (TraceM (Step A) (TraceState Mem unit))]
    [DialectExtCall d (TraceM (Step A) (TraceState Mem unit))] [DialectSignature d] in
/-- A path truncated from a trace whose steps took all of its fuel is
truncated from any trace that this one starts. -/
theorem TraceEnd.Truncated.append_of_bound {n : Nat} {os : List (Operation d)} {e : End}
    {t : List (Step A)} (h : e.Truncated M W n os t)
    (hb : ∃ c, M.CallChain os c ∧ n ≤ W * Step.ticks t + c) (t' : List (Step A)) :
    e.Truncated M W n os (t ++ t') := by
  obtain ⟨t₀, s₀, rfl, hp, ht₀, hb₀⟩ := h
  refine ⟨t₀, s₀, rfl, hp.trans (List.prefix_append _ _), ht₀, .inr ?_⟩
  rcases hb₀ with rfl | hb₀
  · exact hb
  · exact hb₀

omit [DecidableEq d.Ty] [DecidableEq Mem] [DialectDenote d (TraceM (Step A) (TraceState Mem unit))]
    [DialectExtCall d (TraceM (Step A) (TraceState Mem unit))] [DialectSignature d] in
/-- A cut, after a trace of no step, is a cut. -/
theorem TraceEnd.Cut.after_zero {j n : Nat} {os : List (Operation d)} {t : List (Step A)}
    (ht : Step.ticks t = 0) {e : End} :
    ∀ {e' : End}, e.Cut M W j n os e' → (e.after t).Cut M W j n os (e'.after t)
  | .ok (.ok (.ret _), _, _), .inl ⟨hj, he⟩ => .inl ⟨hj, by rw [he]; rfl⟩
  | .ok (.ok (.ret _), _, _), .inr ⟨hk, h⟩ => .inr ⟨hk, h.after_zero ht⟩
  | .ok (.ok .fuelExhausted, _, _), h => TraceEnd.Truncated.after_zero h ht
  | .error _, .inl he => .inl (by rw [he]; rfl)
  | .error _, .inr h => .inr (h.after_zero ht)
  | .ok (.error _, _, _), h => h.elim

variable {m j : Nat} {g : Func d} {args : List (DVal d)} {body : List (Operation d)}
  {s : TraceState Mem unit}

variable (A) in
/-- A return of a traced call is paced as its callee's ops' are, from the
callee's ops, when the hooks show no step. -/
theorem Func.traceCall_paced (hooks : HooksNoStep A (TraceState Mem unit) d)
    (hone : OpsOneStep d A (TraceState Mem unit)) (hW : ∀ os c, M.CallChain os c → c + 2 ≤ W)
    {U : Nat} {e : End} (h : Func.traceCall (Step A) M U g args body s e) :
    TraceEnd.RetPaced M W U body e := by
  rcases e with ⟨_, _⟩ | ⟨(_ | (⟨vs, k⟩ | _)), t, s'⟩ <;> try trivial
  obtain ⟨args', s₂, vs', t₃, s₃, hr, ht⟩ := Func.traceCall_ret_ticks hooks h
  have hp := Func.traceOps_retPaced A hooks hone hW U _ _ _ _ _ hr (TraceEnd.notStuck_ok _ _ _)
  obtain ⟨h₁, h₂, c, hc, h₃⟩ := hp
  refine ⟨?_, ?_, c, hc, ?_⟩ <;> rw [ht] <;> omega

variable (A) in
/-- A traced call's path with `j` more steps of fuel that is not stuck is cut
to a path of the call with `m`, when its callee's ops are so cut (`ih`) and
paced (`hpace`), and the hooks show no step. -/
theorem Func.traceCall_cut (hooks : HooksNoStep A (TraceState Mem unit) d)
    (ih : ∀ (env : Env d) (s : TraceState Mem unit) (e' : End),
      Func.traceOps (Step A) M (m + j) g env body s e' → TraceEnd.NotStuck e' →
      ∃ e, Func.traceOps (Step A) M m g env body s e ∧ e.Cut M W j m body e')
    (hpace : ∀ (env : Env d) (s : TraceState Mem unit) (e' : End),
      Func.traceOps (Step A) M (m + j) g env body s e' → TraceEnd.NotStuck e' →
      TraceEnd.RetPaced M W (m + j) body e')
    {e' : End} (h : Func.traceCall (Step A) M (m + j) g args body s e')
    (hne : TraceEnd.NotStuck e') :
    ∃ e, Func.traceCall (Step A) M m g args body s e ∧ e.Cut M W j m body e' := by
  have hp := HooksNoStep.places hooks
  have mk := fun {e : End} (h : Func.TCallPath M m g args body s e) => Func.traceCall_iff.2 h
  -- A return of the callee's ops only in the longer run: the shorter runs
  -- out of fuel, all of it spent on the steps of the ops.
  have bound : ∀ {env : Env d} {s₂ : TraceState Mem unit} {vs : List (DVal d)} {k : Nat}
      {t₃ : List (Step A)} {s₃ : TraceState Mem unit} {e₁ : End}, Func.traceOps (Step A) M (m + j) g env body s₂
      (.ok (.ok (.ret (vs, k)), t₃, s₃)) → k < j → TraceEnd.Truncated M W m body e₁ t₃ →
      ∀ t₄, TraceEnd.Truncated M W m body e₁ (t₃ ++ t₄) := by
    intro env s₂ vs k t₃ s₃ e₁ hr hk htr t₄
    obtain ⟨-, -, c, hc, hb⟩ := hpace _ _ _ hr (TraceEnd.notStuck_ok _ _ _)
    exact htr.append_of_bound ⟨c, hc, by omega⟩ t₄
  cases Func.traceCall_iff.1 h with
  | slotUB hs => exact ⟨_, mk (.slotUB hs), .inl rfl⟩
  | enterUB hs he => exact ⟨_, mk (.enterUB hs he), .inl rfl⟩
  | @body slots t₁ s₁ args' t₂ s₂ e₁' hs he hr hne₁ =>
    have h₁ := hp.1 _ _ _ _ hs
    have h₂ := hp.2.1 _ _ _ _ he
    simp only [TraceEnd.trace] at h₁ h₂
    have hns : TraceEnd.NotStuck e₁' := by
      rintro st t s' rfl
      exact hne st _ _ rfl
    obtain ⟨e₁, h₁', hcut⟩ := ih _ _ _ hr hns
    rcases e₁' with ⟨r, t⟩ | ⟨y, t, s'⟩
    · rcases hcut with rfl | htr
      · exact ⟨_, mk (.body hs he h₁' hne₁), .inl rfl⟩
      · obtain ⟨t₀, s₀, rfl, -⟩ := id htr
        exact ⟨_, mk (.body hs he h₁' fun _ _ _ h => nomatch h),
          .inr ((htr.after_zero h₂).exit.after_zero h₁)⟩
    · rcases y with st | (⟨vs, k⟩ | _)
      · exact absurd rfl (hns st t s')
      · exact absurd rfl (hne₁ _ _ _)
      · obtain ⟨t₀, s₀, rfl, -⟩ := id hcut
        exact ⟨_, mk (.body hs he h₁' fun _ _ _ h => nomatch h),
          (hcut.after_zero h₂).exit.after_zero h₁⟩
  | @leaveUB slots t₁ s₁ args' t₂ s₂ vs k t₃ s₃ r t hs he hr hl =>
    have h₁ := hp.1 _ _ _ _ hs
    have h₂ := hp.2.1 _ _ _ _ he
    simp only [TraceEnd.trace] at h₁ h₂
    obtain ⟨e₁, h₁', hcut⟩ := ih _ _ _ hr (TraceEnd.notStuck_ok _ _ _)
    rcases hcut with ⟨hj, rfl⟩ | ⟨hk, htr⟩
    · exact ⟨_, mk (.leaveUB hs he h₁' hl), .inl rfl⟩
    · obtain ⟨t₀, s₀, rfl, -⟩ := id htr
      exact ⟨_, mk (.body hs he h₁' fun _ _ _ h => nomatch h),
        .inr (((bound hr hk htr t).after_zero h₂).exit.after_zero h₁)⟩
  | @ret slots t₁ s₁ args' t₂ s₂ vs k t₃ s₃ ws t₄ s₄ hs he hr hl =>
    have h₁ := hp.1 _ _ _ _ hs
    have h₂ := hp.2.1 _ _ _ _ he
    simp only [TraceEnd.trace] at h₁ h₂
    obtain ⟨e₁, h₁', hcut⟩ := ih _ _ _ hr (TraceEnd.notStuck_ok _ _ _)
    rcases hcut with ⟨hj, rfl⟩ | ⟨hk, htr⟩
    · exact ⟨_, mk (.ret hs he h₁' hl), .inl ⟨hj, rfl⟩⟩
    · obtain ⟨t₀, s₀, rfl, -⟩ := id htr
      exact ⟨_, mk (.body hs he h₁' fun _ _ _ h => nomatch h),
        .inr ⟨hk, ((bound hr hk htr t₄).after_zero h₂).exit.after_zero h₁⟩⟩

variable (A) in
/-- A traced tail call's path with `j` more steps of fuel that is not stuck
is cut to a path of the tail call with `m`, when its callee's ops are so cut
(`ih`) and the hook that gives the callee its arguments shows no step. -/
theorem Func.traceTail_cut (hooks : HooksNoStep A (TraceState Mem unit) d)
    (ih : ∀ (env : Env d) (s : TraceState Mem unit) (e' : End),
      Func.traceOps (Step A) M (m + j) g env body s e' → TraceEnd.NotStuck e' →
      ∃ e, Func.traceOps (Step A) M m g env body s e ∧ e.Cut M W j m body e')
    {e' : End} (h : Func.traceTail (Step A) M (m + j) g args body s e')
    (hne : TraceEnd.NotStuck e') :
    ∃ e, Func.traceTail (Step A) M m g args body s e ∧ e.Cut M W j m body e' := by
  have hp := HooksNoStep.places hooks
  rcases Func.traceTail_iff.1 h with ⟨r, t, he, rfl⟩ | ⟨args', t₁, s₁, e₁', he, hr, rfl⟩
  · exact ⟨_, Func.traceTail_iff.2 (.inl ⟨r, t, he, rfl⟩), .inl rfl⟩
  · have h₁ := hp.2.1 _ _ _ _ he
    simp only [TraceEnd.trace] at h₁
    obtain ⟨e₁, h₁', hcut⟩ := ih _ _ _ hr hne.of_after
    exact ⟨_, Func.traceTail_iff.2 (.inr ⟨args', t₁, s₁, e₁, he, h₁', rfl⟩), hcut.after_zero h₁⟩

end Koan
