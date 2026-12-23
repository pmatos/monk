import Koan.Execution.TraceFollow

/-!
# A black box whose callee diverges in the target

The one case of `TCfg.Follows.step` (`Koan.Execution.TraceFollowStep`)
where the source does not follow the target by a move: a call or tail call
of a black box whose callee diverges in the target. The target's callee then
shows the stream at every budget, so its traced runs diverge
(`TShows.toObservable`), and the black box gives the source's callee UB, or
divergence whose stream the target's refines, which the source's call shows
at every budget too (`TCfg.Allows.callBox`, `TCfg.Allows.tailBox`).

A black box speaks only of whole calls, from the traced state the call
starts in. With hooks that show nothing, the target's callee shows its
stream from its entry as its call does (`TCfg.exh_iff_traceFrom`). A tail
call's callee, from the traced state with its caller's frame left, is a
call's only when the places of the functions that run do the default,
which `TCfg.Allows.tailBox` keeps until
#293 lets a black box speak of tail calls.
-/

namespace Koan

open Memory

variable {A : Type} [HRefinement A A] {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem]
  {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d (TraceM (Step A) (TraceState Mem unit))]
  [DialectExtCall d (TraceM (Step A) (TraceState Mem unit))] [TyRefinement d.Ty] {M M' : Module d}

variable {atCall : Func d → CallInputRel d (TraceState Mem unit)}

/-- A call of a black box whose callee shows a closed stream at every budget
in the target, from its entry, after acts that refine the source's call's,
on arguments and from a traced state that refine the source's at the black
box's entry condition: the source's call allows the stream, after the call's
acts, when hooks show nothing and every path of every op shows one step. -/
theorem TCfg.Allows.callBox (hsil : HooksSilent (Step A) (TraceState Mem unit) d)
    (hone : OpsOneStep d A (TraceState Mem unit)) (hcalls : TraceCallsRefined A Mem unit M M' atCall)
    {f : Func d} {env : Env d} {o : Operation d} {os : List (Operation d)}
    {s s₁ s'₁ s'₂ : TraceState Mem unit} {args : HVector toType (sig o.op)} {δ : Nat} {sym : Name}
    {ts : List d.Ty} {cargs cargs' : HVector toType ts} {t₀ t₀' t₁' : List (Step A)}
    {g g' : Func d} {body' : List (Operation d)} {genv' env'₁ : Env d}
    (hreg : o.ownsCoreRegion = false) (hargs : env.operands (sig o.op) o.operands = .ok args)
    (hT : isTerminator o.op = false) (hc₀ : Func.TCallsAt M o args s δ sym ts cargs 0 t₀ s₁)
    (hg : M.func? sym = some g) (hg' : M'.func? sym = some g')
    (hsame : ¬M'.func? sym = M.func? sym) (hcr : cargs.Forall₂ TyRefinement.IsRefinedBy cargs')
    (ht₀ : t₀ ⊑ t₀') (hs₁ : s₁ ⊑ s'₁) (hbox : atCall g cargs.toDVals s₁ cargs'.toDVals s'₁)
    (hen' : g'.enter cargs'.toDVals = .ok (body', genv'))
    (hE' : Func.TEnters (Step A) g' cargs'.toDVals s'₁ t₁' s'₂ env'₁)
    {T₁ : Nat → Option A} {K₁ : Nat → Nat}
    (hshow : TShows (TCfg.exh A M' ⟨g', env'₁, body', s'₂⟩) T₁ K₁) (hcl : Stream.Closed T₁) :
    TCfg.Allows M ⟨f, env, o :: os, s⟩ (Stream.cat (Step.actsOf (t₀' ++ t₁')) T₁) := by
  obtain rfl := hE'.silent hsil
  rw [List.append_nil]
  obtain ⟨g₁, g'', hg₁, hg'', bb⟩ := (hcalls.1 sym).resolve_left hsame
  obtain rfl : g = g₁ := Option.some.inj (hg.symm.trans hg₁)
  obtain rfl : g' = g'' := Option.some.inj (hg'.symm.trans hg'')
  have hsig := bb.sig hen'
  have hcast : ((cargs.cast hsig) : HVector toType _).toDVals = cargs.toDVals :=
    HVector.toDVals_cast _ _
  have hcast' : ((cargs'.cast hsig).cast bb.params.symm : HVector toType _).toDVals =
      cargs'.toDVals := by rw [HVector.toDVals_cast, HVector.toDVals_cast]
  have hen'' : g'.enter ((cargs'.cast hsig).cast bb.params.symm).toDVals = .ok (body', genv') :=
    hcast' ▸ hen'
  have hE'' : Func.TEnters (Step A) g' ((cargs'.cast hsig).cast bb.params.symm).toDVals s'₁ []
      s'₂ env'₁ := by rw [hcast']; exact hE'
  have hshow' := hshow.mono fun n mt h => (TCfg.exh_iff_traceFrom hen'' n mt).2
    ⟨[], s'₂, env'₁, mt, hE'', h, rfl⟩
  obtain ⟨t₁, ht₁, hdiv, hact⟩ := hshow'.toObservable hcl
  obtain ⟨to, hto, hle⟩ := bb.refines _ _ s₁ s'₁ (HVector.forall₂_cast hsig hcr) hs₁
    (by simpa only [HVector.toDVals_cast] using hbox) t₁ ht₁
  match to, hto, hle with
  | .ub tr r, ⟨N, mt, hN, htr⟩, hle =>
    obtain ⟨body, genv, hen, h⟩ := Func.traceFrom_ub_iff.1 hN
    rw [hcast] at hen h
    refine .inl ⟨_, r, t₀ ++ mt, (Func.tStepPath_iff (f := f) (os := os)
      (TraceEnd.notStuck_error _ _)).2 (.callUB hreg hargs hT (hc₀.at N) hg hen h), ?_⟩
    rw [Step.actsOf_append]
    refine Stream.ShowsRefined.cat (Step.actsOf_isRefinedBy ht₀) fun i a ha => ?_
    obtain ⟨b, hb, hab⟩ := hle i a (htr ▸ ha)
    exact ⟨b, hact i ▸ hb, hab⟩
  | .ret _ _, _, hle =>
    match t₁, hdiv with
    | .diverge _, _ | .reacts _, _ => exact (hle : False).elim
  | .diverge tr₀, hto, hle | .reacts T₀, hto, hle =>
    obtain ⟨K, hK⟩ := TShows.ofObservable hto trivial
    refine .inr ⟨_, _, TShows.step (TCfg.call_tStep (f := f) (env := env) (os := os) hone hreg
      hargs hT hc₀ hg hcast) hK, Stream.IsRefinedBy.cat (Step.actsOf_isRefinedBy ht₀) fun i => ?_⟩
    rw [← hact i]
    exact TOutcome.stream_isRefinedBy (by exact trivial) hdiv hle i

/-- A tail call of a black box whose callee shows a closed stream at every
budget in the target, from its entry, after acts that refine the source's
tail call's, on arguments and from a traced state that refine the source's,
whose caller's frames left meet the black box's entry condition: the
source's tail call allows the stream, after the tail call's acts, when
every path of every op shows one step, with the default hooks at the places
of both modules' functions or no black box (#293). -/
theorem TCfg.Allows.tailBox (hsil : HooksSilent (Step A) (TraceState Mem unit) d)
    (hone : OpsOneStep d A (TraceState Mem unit))
    (h293 : M.HooksDefaultOn₂ (TraceM (Step A) (TraceState Mem unit)) M' ∨ ∀ x, M.func? x = M'.func? x)
    (hcalls : TraceCallsRefined A Mem unit M M' atCall)
    {f : Func d} {env : Env d} {o : Operation d} {os : List (Operation d)}
    {s s₁ s'₁ s'₂ : TraceState Mem unit} {args : HVector toType (sig o.op)} {δ : Nat} {sym : Name}
    {ts : List d.Ty} {cargs cargs' : HVector toType ts} {t₀ t₀' t₁' : List (Step A)}
    {g g' : Func d} {body' : List (Operation d)} {genv' env'₁ : Env d}
    (hreg : o.ownsCoreRegion = false) (hargs : env.operands (sig o.op) o.operands = .ok args)
    (hT : isTerminator o.op = true) (hos : os = [])
    (hc₀ : Func.TTailsAt M f o args s δ sym ts cargs 0 t₀ s₁)
    (hg : M.func? sym = some g) (hgr : g.results = f.results) (hg' : M'.func? sym = some g')
    (hsame : ¬M'.func? sym = M.func? sym) (hcr : cargs.Forall₂ TyRefinement.IsRefinedBy cargs')
    (ht₀ : t₀ ⊑ t₀') (hs₁ : s₁ ⊑ s'₁)
    (hbox : atCall g cargs.toDVals { s₁ with mem := s₁.mem.exit } cargs'.toDVals
      { s'₁ with mem := s'₁.mem.exit })
    (hen' : g'.enter cargs'.toDVals = .ok (body', genv'))
    (hE' : Func.TTailEnters (Step A) g' cargs'.toDVals s'₁ t₁' s'₂ env'₁)
    {T₁ : Nat → Option A} {K₁ : Nat → Nat}
    (hshow : TShows (TCfg.exh A M' ⟨g', env'₁, body', s'₂⟩) T₁ K₁) (hcl : Stream.Closed T₁) :
    TCfg.Allows M ⟨f, env, o :: os, s⟩ (Stream.cat (Step.actsOf (t₀' ++ t₁')) T₁) := by
  have hQ := h293.resolve_right fun h => hsame (h sym).symm
  obtain ⟨rfl, rfl, rfl⟩ := hE'.eq_default (hQ.2.func hg')
  rw [List.append_nil]
  rw [← Func.enter_env hen'] at hshow
  obtain ⟨g₁, g'', hg₁, hg'', bb⟩ := (hcalls.1 sym).resolve_left hsame
  obtain rfl : g = g₁ := Option.some.inj (hg.symm.trans hg₁)
  obtain rfl : g' = g'' := Option.some.inj (hg'.symm.trans hg'')
  have hsig := bb.sig hen'
  have hcast : ((cargs.cast hsig) : HVector toType _).toDVals = cargs.toDVals :=
    HVector.toDVals_cast _ _
  have hcast' : ((cargs'.cast hsig).cast bb.params.symm : HVector toType _).toDVals =
      cargs'.toDVals := by rw [HVector.toDVals_cast, HVector.toDVals_cast]
  have hen'' : g'.enter ((cargs'.cast hsig).cast bb.params.symm).toDVals = .ok (body', genv') :=
    hcast' ▸ hen'
  have hshow' := hshow.congr
    (TCfg.exh_iff_traceFrom_default (hQ.2.func hg') (s := { s'₁ with mem := s'₁.mem.exit }) hen'')
  obtain ⟨t₁, ht₁, hdiv, hact⟩ := hshow'.toObservable hcl
  obtain ⟨to, hto, hle⟩ := bb.refines _ _ _ _ (HVector.forall₂_cast hsig hcr)
    (TraceState.IsRefinedBy.exit hs₁) (by simpa only [HVector.toDVals_cast] using hbox) t₁ ht₁
  match to, hto, hle with
  | .ub tr r, ⟨N, mt, hN, htr⟩, hle =>
    obtain ⟨body, genv, hen, h⟩ := Func.traceFrom_ub_iff.1 hN
    rw [hcast] at hen h
    obtain ⟨e, he, hee⟩ := Func.traceTail_of_call (hQ.1.func hg) hen h
    obtain rfl : e = .error (r, mt) := by
      rcases e with ⟨_, _⟩ | ⟨_, _, _⟩
      · cases hee
        rfl
      · cases hee
    refine .inl ⟨_, r, t₀ ++ mt, (Func.tStepPath_iff (f := f) (os := os)
      (TraceEnd.notStuck_error _ _)).2 (.tail hreg hargs hT hos (hc₀.at N) hg hgr hen he), ?_⟩
    rw [Step.actsOf_append]
    refine Stream.ShowsRefined.cat (Step.actsOf_isRefinedBy ht₀) fun i a ha => ?_
    obtain ⟨b, hb, hab⟩ := hle i a (htr ▸ ha)
    exact ⟨b, hact i ▸ hb, hab⟩
  | .ret _ _, _, hle =>
    match t₁, hdiv with
    | .diverge _, _ | .reacts _, _ => exact (hle : False).elim
  | .diverge tr₀, hto, hle | .reacts T₀, hto, hle =>
    obtain ⟨K, hK⟩ := TShows.ofObservable hto trivial
    obtain ⟨mt₀, hmt₀, -⟩ := hK 0
    obtain ⟨body, genv, -, hen, -⟩ := Func.traceFrom_exhausted_iff.1 hmt₀
    have hen₀ := hen
    rw [hcast] at hen₀
    have hK' := hK.congr fun n mt => (TCfg.exh_iff_traceFrom_default (M := M) (hQ.1.func hg) hen n mt).symm
    have hE : Func.TTailEnters (Step A) g cargs.toDVals s₁ [] { s₁ with mem := s₁.mem.exit.enter }
        genv := by
      rw [show genv = g.bindParams cargs.toDVals from Func.enter_env hen₀]
      exact Func.TTailEnters.default (hQ.1.func hg)
    have := TShows.step ((TCfg.Move.tail (M := M) (f := f) (env := env) (os := os)
      (s := s) hreg hargs hT hos hc₀ hg hgr hen₀ hE).tStep hsil hone) hK'
    rw [List.append_nil] at this
    refine .inr ⟨_, _, this, Stream.IsRefinedBy.cat (Step.actsOf_isRefinedBy ht₀) fun i => ?_⟩
    rw [← hact i]
    exact TOutcome.stream_isRefinedBy (by exact trivial) hdiv hle i

end Koan
