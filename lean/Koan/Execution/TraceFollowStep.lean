import Koan.Execution.TraceFollow
import Koan.Execution.TraceCallSource

/-!
# One move of the target, followed by the source

For each move of the target, a source configuration that follows the target's
allows the stream that the move puts before what the target shows after it, or
follows with a move whose acts the target's refine (`TCfg.Follows.step`). The
successor pair stays in the guard. A declaration requires agreement on the
selected call. A changed callee requires its black-box entry condition. The
cases are those of `Koan.Execution.TraceFollow`. The one case where the source
does not follow is a call or tail call of a black box whose callee diverges in
the target:
the target's callee then shows the stream at every budget, so its traced runs
diverge (`TShows.toObservable`), and the black box gives the source's callee
UB, or divergence whose stream the target's refines, which the source's call
shows at every budget too.
-/

namespace Koan

open Memory

variable {A : Type} [HRefinement A A] {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem]
  {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d (TraceM (Step A) (TraceState Mem unit))]
  [DialectExtCall d (TraceM (Step A) (TraceState Mem unit))] [TyRefinement d.Ty] {M M' : Module d}

variable {agree : TraceAgree d (TraceState Mem unit)}
  {G : TCfg d Mem unit → TCfg d Mem unit → Prop}
  {atCall : Func d → CallInputRel d (TraceState Mem unit)}

/-- A source configuration that follows a target's, for each move of the
target, allows the stream that the move puts before a closed stream that the
target shows after it at every budget, or follows with a move whose acts the
target's refine, when every call names the same function in both modules or a
traced black box, and the ops of the source module's functions that run by
their own rule are monotone. -/
theorem TCfg.Follows.step [HooksDefault d (TraceM (Step A) (TraceState Mem unit))]
    (hone : OpsOneStep d A (TraceState Mem unit))
    (hmono : ∀ g ∈ M.funcs, g.TraceOpsMonotone (Step A) (TraceState Mem unit) agree)
    (hcalls : TraceCallsRefined A Mem unit M M' atCall) (hG : TCfg.Guard A agree M M' G atCall) {c c' c'₁ : TCfg d Mem unit}
    {t' : List (Step A)} {F' : Nat} (hc : c.Follows A c' agree G) (hmv : TCfg.Move A M' c' c'₁ t' F')
    {T₁ : Nat → Option A} {K₁ : Nat → Nat} (hshow : TShows (c'₁.exh A M') T₁ K₁)
    (hcl : Stream.Closed T₁) :
    c.Allows M (Stream.cat (Step.actsOf t') T₁) ∨
      ∃ c₁ t F, TCfg.Move A M c c₁ t F ∧ c₁.Follows A c'₁ agree G ∧ Step.actsOf t ⊑ Step.actsOf t' := by
  rcases c with ⟨f, env, os, s⟩
  obtain ⟨⟨hf, hos, henv, hs⟩, hfm, hops, hGc⟩ := hc
  dsimp only at hf hos henv hs hfm hops
  have ubActs : ∀ {N r t₀}, TCfg.ub A M ⟨f, env, os, s⟩ N r t₀ →
      List.IsRefinedPrefix (Step.actsOf t₀) (Step.actsOf t') →
      TCfg.Allows M ⟨f, env, os, s⟩ (Stream.cat (Step.actsOf t') T₁) := fun hu hle =>
    .inl ⟨_, _, _, hu, Stream.ShowsRefined.of_prefix hle T₁⟩
  have mk : ∀ {N : Nat} {o : Operation d} {os' : List (Operation d)} {e}, os = o :: os' →
      Func.TStepPath M N f env o os' s e → TraceEnd.NotStuck e →
      Func.traceOps (Step A) M (N + 1) f env os s e := fun hos' h hne =>
    hos' ▸ (Func.tStepPath_iff hne).2 h
  -- The source's call, or the source's rule that picks the callee hitting UB.
  have src : ∀ {o : Operation d} {os' : List (Operation d)} {args args' : HVector toType (sig o.op)}
      {s' : TraceState Mem unit} {δ sym ts} {cargs' : HVector toType ts} {t₀' s'₁},
      os = o :: os' → s ⊑ s' → isTerminator o.op = false →
      args.Forall₂ TyRefinement.IsRefinedBy args' →
      Func.TCallsAt M' o args' s' δ sym ts cargs' 0 t₀' s'₁ →
      (∃ (cargs : HVector toType ts) (t₀ : List (Step A)) (s₁ : TraceState Mem unit),
        Func.TCallsAt M o args s δ sym ts cargs 0 t₀ s₁ ∧
          cargs.Forall₂ TyRefinement.IsRefinedBy cargs' ∧ t₀ ⊑ t₀' ∧ s₁ ⊑ s'₁) ∨
      (callee? o.op = some .picked ∧ ∃ (r : String) (t : List (Step A)),
        DialectDenote.pick (m := TraceM (Step A) (TraceState Mem unit)) o.op
          (M.callable (sig o.op).tail (returnTypes o.op)) args s (.error (r, t)) ∧
        List.IsRefinedPrefix t t₀') := fun hos' hs hT hr hc => by
    subst hos'
    exact hc.source hr hs hcalls.2.2 fun hpc => ((hops _ List.mem_cons_self).2.2 hpc).1
  have hext : ∀ {o : Operation d} {os' : List (Operation d)}, os = o :: os' →
      TraceMonotoneOps (Step A) (TraceState Mem unit) [o] agree := fun hos' o' h => by
    subst hos'
    rw [List.mem_singleton.1 h]
    exact hops _ List.mem_cons_self
  have next : ∀ {c₁' : TCfg d Mem unit} {tr' : List (Step A)} {F'},
      TCfg.Next A M' c' c₁' tr' F' → c₁'.f = f →
      TraceMonotoneOps (Step A) (TraceState Mem unit) c₁'.os agree →
      (∃ c₁ tr F, TCfg.Next A M ⟨f, env, os, s⟩ c₁ tr F ∧ c₁.Matched c₁' ∧
        Step.actsOf tr ⊑ Step.actsOf tr') →
      ∃ c₁ tr F, TCfg.Move A M ⟨f, env, os, s⟩ c₁ tr F ∧ c₁.Follows A c₁' agree G ∧
        Step.actsOf tr ⊑ Step.actsOf tr' := by
    intro c₁' tr' F' hn' hf₁ hops₁ hsrc
    obtain ⟨c₁, tr, F, hn, hm, ht, hG₁⟩ := hG.next hGc hn' hsrc
    exact ⟨c₁, tr, F, hn.move, ⟨hm, (hm.f.trans hf₁) ▸ hfm,
      hm.os ▸ hops₁, hG₁⟩, ht⟩
  cases hmv with
  | @denote _ _ o os' s' s'₁ args' rs' t' hreg hargs' hT hcn hx' hlen' =>
    subst hf hos
    obtain ⟨args, hargs, hr⟩ := henv.operands hargs'
    have hmo := (hops o List.mem_cons_self).1 hcn
    obtain ⟨e, he, hle⟩ := ((hmo args args' hr).1 hT) s s' hs
      (hG.operation hGc rfl rfl hargs hargs' hreg hT hcn) _ hx'
    rcases e with ⟨r, t₀⟩ | ⟨rs, t, s₁⟩
    · exact .inl (ubActs (mk (N := 0) rfl (.denoteUB hreg hargs hT hcn he) (TraceEnd.notStuck_error _ _))
        (Step.actsOf_isRefinedPrefix hle))
    · obtain ⟨hrs, ht, hs₁⟩ := hle
      have hvs := HVector.toDVals_isRefinedBy hrs
      refine .inr (next (.denote hreg hargs' hT hcn hx' hlen') rfl
        (fun o' h => hops o' (List.mem_cons_of_mem _ h)) ?_)
      exact ⟨_, t, 1, .denote hreg hargs hT hcn he
        (hlen'.trans (DVals.length_eq_of_isRefinedBy hvs).symm),
        ⟨rfl, rfl, henv.zip_append _ hvs, hs₁⟩,
        Step.actsOf_isRefinedBy ht⟩
  | @ext _ _ o os' s' s'₁ s'₂ args' δ sym ts cargs' t₀' vs' tx' hreg hargs' hT hcs hg' hd' hx' hty'
      hlen' =>
    subst hf
    obtain ⟨args, hargs, hr⟩ := henv.operands hargs'
    obtain ⟨hg, hd⟩ := hcalls.ext hg' hd'
    obtain ⟨cargs, t₀, s₁, hc₀, hcr, ht₀, hs₁⟩ | ⟨hpc, r, tp, hpu, htp⟩ := src hos hs hT hr hcs
    case inr =>
      exact .inl (ubActs (mk (N := 0) hos (.pickUB hreg hargs hT hpc hpu) (TraceEnd.notStuck_error _ _))
        (Step.actsOf_isRefinedPrefix (htp.append_right _)))
    obtain ⟨cargs, t₀, s₁, hc₀, hcr, ht₀, hs₁, hag⟩ :=
      hG.ext hGc hos rfl hargs hargs' hreg hT hcs hg' hd' ⟨cargs, t₀, s₁, hc₀, hcr, ht₀, hs₁⟩
    obtain ⟨e, he, hle⟩ := hc₀.extMonotone hT (hext hos) cargs _ hcr s₁ _ hs₁ hag _ hx'
    rcases e with ⟨r, t₁⟩ | ⟨vs, t, s₂⟩
    · refine .inl (ubActs (mk hos (.extUB hreg hargs hT hc₀ hg hd he) (TraceEnd.notStuck_error _ _)) ?_)
      rw [Step.actsOf_append, Step.actsOf_append]
      exact (Step.actsOf_isRefinedPrefix hle).append_left (Step.actsOf_isRefinedBy ht₀)
    · obtain ⟨hvs, ht, hs₂⟩ := hle
      subst hos
      refine .inr (next (.ext hreg hargs' hT hcs hg' hd' hx' hty' hlen') rfl
        (fun o' h => hops o' (List.mem_cons_of_mem _ h)) ?_)
      refine ⟨_, t₀ ++ t, δ + 1, .ext hreg hargs hT hc₀ hg hd he
        ((DVals.types_eq_of_isRefinedBy hvs).trans hty')
        (hlen'.trans (DVals.length_eq_of_isRefinedBy hvs).symm),
        ⟨rfl, rfl, henv.zip_append _ hvs, hs₂⟩,
        ?_⟩
      rw [Step.actsOf_append, Step.actsOf_append]
      exact List.IsRefinedBy.append (Step.actsOf_isRefinedBy ht₀) (Step.actsOf_isRefinedBy ht)
  | @goto _ _ env'₁ o os' s' s'₁ args' i t' b hreg hargs' hT hos' hx' hj' hcn =>
    subst hf hos
    obtain ⟨args, hargs, hr⟩ := henv.operands hargs'
    have hmo := (hops o List.mem_cons_self).1 hcn
    obtain ⟨e, he, hle⟩ := ((hmo args args' hr).2 hT) s s' hs _ hx'
    rcases e with ⟨r, t₀⟩ | ⟨x, t, s₁⟩
    · exact .inl (ubActs (mk (N := 0) rfl (.exitUB hreg hargs hT hos' he hcn)
        (TraceEnd.notStuck_error _ _)) (Step.actsOf_isRefinedPrefix hle))
    · obtain ⟨rfl, ht, hs₁⟩ := hle
      obtain ⟨env₁, hj, henv₁⟩ := henv.jump hj'
      refine .inr (next (.goto hreg hargs' hT hos' hx' hj' hcn) rfl (hfm.jump hj) ?_)
      exact ⟨_, t, 1, .goto hreg hargs hT hos' he hj hcn,
        ⟨rfl, rfl, henv₁, hs₁⟩, Step.actsOf_isRefinedBy ht⟩
  | @ret _ _ o os' s' s'₁ s'₂ args' δ sym ts cargs' t₀' g₀ body' genv' U k' vs' tx' hreg hargs' hT hcs
      hg' hen' hx' hty' hlen' =>
    subst hf
    obtain ⟨args, hargs, hr⟩ := henv.operands hargs'
    obtain ⟨cargs, t₀, s₁, hc₀, hcr, ht₀, hs₁⟩ | ⟨hpc, r, tp, hpu, htp⟩ := src hos hs hT hr hcs
    case inr =>
      exact .inl (ubActs (mk (N := 0) hos (.pickUB hreg hargs hT hpc hpu) (TraceEnd.notStuck_error _ _))
        (Step.actsOf_isRefinedPrefix (htp.append_right _)))
    obtain ⟨cargs, t₀, s₁, hc₀, hcr, ht₀, hs₁, hGe, hbox⟩ :=
      hG.call hcalls hGc hos rfl hargs hargs' hreg hT hcs hg' hen' hc₀ hcr ht₀ hs₁
    obtain ⟨g, p, hg, hen, hm⟩ := hcalls.callee_allowed hmono hg' hcr hs₁ (p' := (_, _)) hen' hGe hbox
      (fun hgm hbm env₀ env₀' h t₀ t₀' ht hGt e₀ he₀ => Func.traceOps_tAllowed hmono hcalls
        hG _ _ env₀ env₀' _ t₀ t₀' hgm hbm h ht hGt e₀ he₀) hx' trivial
    rcases hm with ⟨N, r, mt, hN, hle⟩ | ⟨N, vs, k, t, s₂, hN, hvs, ht, hs₂⟩
    · refine .inl (ubActs (mk hos (.callUB hreg hargs hT (hc₀.at N) hg hen hN)
        (TraceEnd.notStuck_error _ _)) ?_)
      rw [Step.actsOf_append, Step.actsOf_append]
      exact hle.append_left (Step.actsOf_isRefinedBy ht₀)
    · subst hos
      refine .inr (next (.ret hreg hargs' hT hcs hg' hen' hx' hty' hlen') rfl
        (fun o' h => hops o' (List.mem_cons_of_mem _ h)) ?_)
      refine ⟨_, t₀ ++ t, N + δ + 1, .ret hreg hargs hT hc₀ hg hen hN
        ((DVals.types_eq_of_isRefinedBy hvs).trans hty')
        (hlen'.trans (DVals.length_eq_of_isRefinedBy hvs).symm),
        ⟨rfl, rfl, henv.zip_append _ hvs, hs₂⟩,
        ?_⟩
      rw [Step.actsOf_append, Step.actsOf_append]
      exact List.IsRefinedBy.append (Step.actsOf_isRefinedBy ht₀) ht
  | @enter _ _ o os' s' s'₁ args' δ sym ts cargs' t₀' g' body' genv' hreg hargs' hT hcs hg' hen' =>
    subst hf
    obtain ⟨args, hargs, hr⟩ := henv.operands hargs'
    obtain ⟨cargs, t₀, s₁, hc₀, hcr, ht₀, hs₁⟩ | ⟨hpc, r, tp, hpu, htp⟩ := src hos hs hT hr hcs
    case inr =>
      exact .inl (ubActs (mk (N := 0) hos (.pickUB hreg hargs hT hpc hpu) (TraceEnd.notStuck_error _ _))
        (Step.actsOf_isRefinedPrefix htp))
    subst hos
    obtain ⟨cargs, t₀, s₁, hc₀, hcr, ht₀, hs₁, hGe, hbox⟩ :=
      hG.call hcalls hGc rfl rfl hargs hargs' hreg hT hcs hg' hen' hc₀ hcr ht₀ hs₁
    by_cases hsame : M'.func? sym = M.func? sym
    · have hg : M.func? sym = some g' := hsame ▸ hg'
      obtain ⟨genv, hen, hgenv⟩ := Func.enter_isRefinedBy (HVector.toDVals_isRefinedBy hcr) hen'
      have hgm := hmono g' (List.mem_of_find?_eq_some hg)
      exact .inr ⟨_, t₀, δ + 1, .enter hreg hargs hT hc₀ hg hen,
        ⟨⟨rfl, rfl, hgenv, TraceState.IsRefinedBy.enter hs₁⟩, hgm, hgm.enter hen, hGe hsame genv hen⟩,
        Step.actsOf_isRefinedBy ht₀⟩
    obtain ⟨g, g'', hg, hg'', bb⟩ := (hcalls.1 sym).resolve_left hsame
    have hgg : g' = g'' := Option.some.inj (hg'.symm.trans hg'')
    subst hgg
    -- A call of a black box whose callee diverges in the target.
    refine .inl ?_
    have hsig := bb.sig hen'
    have hcast : ((cargs.cast hsig) : HVector toType _).toDVals = cargs.toDVals :=
      HVector.toDVals_cast _ _
    have hcast' : ((cargs'.cast hsig).cast bb.params.symm : HVector toType _).toDVals =
        cargs'.toDVals := by rw [HVector.toDVals_cast, HVector.toDVals_cast]
    have hen'' : g'.enter ((cargs'.cast hsig).cast bb.params.symm).toDVals = .ok (body', genv') :=
      hcast' ▸ hen'
    have hshow' := hshow.congr (TCfg.exh_iff_traceFrom hen'')
    obtain ⟨t₁, ht₁, hdiv, hact⟩ := hshow'.toObservable hcl
    obtain ⟨to, hto, hle⟩ := bb.refines _ _ s₁ s'₁ (HVector.forall₂_cast hsig hcr) hs₁
      (by simpa only [HVector.toDVals_cast] using hbox g hg (fun heq => hsame (hg'.trans ((heq ▸ hg).symm)))) t₁ ht₁
    match to, hto, hle with
    | .ub tr r, ⟨N, mt, hN, htr⟩, hle =>
      obtain ⟨body, genv, hen, h⟩ := Func.traceFrom_ub_iff.1 hN
      rw [hcast] at hen h
      refine .inl ⟨_, r, t₀ ++ mt, mk rfl (.callUB hreg hargs hT (hc₀.at N) hg hen h)
        (TraceEnd.notStuck_error _ _), ?_⟩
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
      have hK' := hK.congr fun n mt => (TCfg.exh_iff_traceFrom (M := M) hen n mt).symm
      have := TShows.step ((TCfg.Move.enter (M := M) (f := f) (env := env) (os := os')
        (s := s) hreg hargs hT hc₀ hg hen₀).tStep hone) hK'
      refine .inr ⟨_, _, this, Stream.IsRefinedBy.cat (Step.actsOf_isRefinedBy ht₀) fun i => ?_⟩
      rw [← hact i]
      exact TOutcome.stream_isRefinedBy (by exact trivial) hdiv hle i

  | @tail _ _ o os' s' s'₁ args' δ sym ts cargs' t₀' g' body' genv' hreg hargs' hT hos' hcs hg' hgr'
      hen' =>
    subst hf hos
    obtain ⟨args, hargs, hr⟩ := henv.operands hargs'
    rcases hcs.source hr hs (Module.tailCallable_of_calls hcalls.1
        (fun _ _ bb => ⟨bb.params, bb.results, bb.resultAttrs⟩) _ _ _)
        (fun hpc => ((hops _ List.mem_cons_self).2.2 hpc).1) with
      ⟨cargs, t₀, s₁, hc₀, hcr, ht₀, hs₁⟩ | ⟨hpc, r, tp, hpu, htp⟩
    case inr =>
      exact .inl (ubActs (mk (N := 0) rfl (.tailPickUB hreg hargs hT hos' hpc hpu)
        (TraceEnd.notStuck_error _ _)) (Step.actsOf_isRefinedPrefix htp))
    obtain ⟨g, hg⟩ : ∃ g, M.func? sym = some g := by
      rcases hcalls.1 sym with heq | ⟨g, _, hg, _⟩
      · exact ⟨g', heq ▸ hg'⟩
      · exact ⟨g, hg⟩
    obtain ⟨cargs, t₀, s₁, hc₀, hcr, ht₀, hs₁, hGe, hbox⟩ :=
      hG.tail hGc rfl rfl hargs hargs' hreg hT hcs hg hg' hen' ⟨cargs, t₀, s₁, hc₀, hcr, ht₀, hs₁⟩
    have hgr : g.results = f.results :=
      (Module.results_of_calls hcalls.1 (fun _ _ bb => bb.results) hg hg').symm.trans hgr'
    by_cases hsame : M'.func? sym = M.func? sym
    · obtain rfl : g = g' := Option.some.inj (hg.symm.trans (hsame ▸ hg'))
      obtain ⟨genv, hen, hgenv⟩ := Func.enter_isRefinedBy (HVector.toDVals_isRefinedBy hcr) hen'
      have hgm := hmono g (List.mem_of_find?_eq_some hg)
      exact .inr ⟨_, t₀, δ + 1, .tail hreg hargs hT hos' hc₀ hg hgr hen,
        ⟨⟨rfl, rfl, hgenv, TraceState.IsRefinedBy.enter (TraceState.IsRefinedBy.exit hs₁)⟩, hgm,
          hgm.enter hen, hGe rfl genv hen⟩, Step.actsOf_isRefinedBy ht₀⟩
    obtain ⟨g₁, g'', hg₁, hg'', bb⟩ := (hcalls.1 sym).resolve_left hsame
    obtain rfl : g₁ = g := Option.some.inj (hg₁.symm.trans hg)
    obtain rfl : g' = g'' := Option.some.inj (hg'.symm.trans hg'')
    -- A tail call of a black box whose callee diverges in the target.
    refine .inl ?_
    have hsig := bb.sig hen'
    have hcast : ((cargs.cast hsig) : HVector toType _).toDVals = cargs.toDVals :=
      HVector.toDVals_cast _ _
    have hcast' : ((cargs'.cast hsig).cast bb.params.symm : HVector toType _).toDVals =
        cargs'.toDVals := by rw [HVector.toDVals_cast, HVector.toDVals_cast]
    have hen'' : g'.enter ((cargs'.cast hsig).cast bb.params.symm).toDVals = .ok (body', genv') :=
      hcast' ▸ hen'
    have hshow' := hshow.congr (TCfg.exh_iff_traceFrom (s := { s'₁ with mem := s'₁.mem.exit }) hen'')
    obtain ⟨t₁, ht₁, hdiv, hact⟩ := hshow'.toObservable hcl
    obtain ⟨to, hto, hle⟩ := bb.refines _ _ _ _ (HVector.forall₂_cast hsig hcr)
      (TraceState.IsRefinedBy.exit hs₁)
      (by simpa only [HVector.toDVals_cast] using hbox (fun heq => hsame (by rw [hg', hg, heq])))
      t₁ ht₁
    match to, hto, hle with
    | .ub tr r, ⟨N, mt, hN, htr⟩, hle =>
      obtain ⟨body, genv, hen, h⟩ := Func.traceFrom_ub_iff.1 hN
      rw [hcast] at hen h
      obtain ⟨e, he, hee⟩ := Func.traceTail_of_call hen h
      obtain rfl : e = .error (r, mt) := by
        rcases e with ⟨_, _⟩ | ⟨_, _, _⟩
        · cases hee
          rfl
        · cases hee
      refine .inl ⟨_, r, t₀ ++ mt, mk rfl (.tail hreg hargs hT hos' (hc₀.at N) hg hgr hen he)
        (TraceEnd.notStuck_error _ _), ?_⟩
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
      have hK' := hK.congr fun n mt => (TCfg.exh_iff_traceFrom (M := M) hen n mt).symm
      have := TShows.step ((TCfg.Move.tail (M := M) (f := f) (env := env) (os := os')
        (s := s) hreg hargs hT hos' hc₀ hg hgr hen₀).tStep hone) hK'
      refine .inr ⟨_, _, this, Stream.IsRefinedBy.cat (Step.actsOf_isRefinedBy ht₀) fun i => ?_⟩
      rw [← hact i]
      exact TOutcome.stream_isRefinedBy (by exact trivial) hdiv hle i

end Koan
