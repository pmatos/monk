import Koan.Execution.TraceFollow
import Koan.Execution.TraceEntersFinite

/-!
# A diverging run through one of its entries

A function's traced runs from a traced state enter its entry block's ops
through one of its call's entries (`TCfg.exh_iff_traceFrom`), and a call may
enter in more than one way (#53). When the runs see a stream at unboundedly
many budgets, and what a call does at the places of a signature shows
nothing and has finitely many outcomes, one entry is taken at unboundedly
many of them: the stream is seen from the entry block's ops after that entry
(`TGood.entry`). It is the configuration that a proof of divergence follows.
-/

namespace Koan

open Memory

variable {E Ans : Type} {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem]
  {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d (TraceM (Step (Act E Ans)) (TraceState Mem unit))]
  [DialectExtCall d (TraceM (Step (Act E Ans)) (TraceState Mem unit))] {M : Module d}

/-- A function's traced runs that see a stream at unboundedly many budgets
see it from the entry block's ops after one of the call's entries, when what
a call does at the places of a signature shows nothing and has finitely many
outcomes. -/
theorem TGood.entry (hsil : HooksSilent (Step (Act E Ans)) (TraceState Mem unit) d)
    (hfinH : HooksStepFinite d E Ans (TraceState Mem unit)) {g : Func d}
    {a : HVector toType (g.params.map (·.2))} {s : TraceState Mem unit}
    {body : List (Operation d)} {genv : Env d} (hen : g.enter a.toDVals = .ok (body, genv))
    {T : Nat → Option (Act E Ans)} {K : Nat → Nat}
    (h : TGood (TRun.exh (g.traceFrom (A := Act E Ans) M (a, s))) T K) :
    ∃ s₁ env, Func.TEnters (Step (Act E Ans)) g a.toDVals s [] s₁ env ∧
      TGood (TCfg.exh (Act E Ans) M ⟨g, env, body, s₁⟩) T K := by
  obtain ⟨L, hL⟩ := Func.TEnters.finite hfinH g a.toDVals s (fun _ => none)
  obtain ⟨⟨t, s₁, env⟩, -, hoft⟩ := List.exists_often_of_mem (L := L)
    (Q := fun m (x : List (Step (Act E Ans)) × TraceState Mem unit × Env d) =>
      Func.TEnters (Step (Act E Ans)) g a.toDVals s x.1 x.2.1 x.2.2 ∧
        ∃ n, m ≤ n ∧ ∃ mt, TCfg.exh (Act E Ans) M ⟨g, x.2.2, body, x.2.1⟩ n mt ∧
          TGood.Sees T K m mt) fun m => by
      obtain ⟨n, hn, mt, hmt, hs⟩ := h m m
      obtain ⟨t, s₁, env, mt₁, hE, hx, rfl⟩ := (TCfg.exh_iff_traceFrom hen n mt).1 hmt
      obtain rfl := hE.silent hsil
      exact ⟨m, Nat.le_refl _, ([], s₁, env), hL _ _ _ hE (fun i a h => nomatch h),
        hE, n, hn, mt₁, hx, hs⟩
  obtain ⟨_, -, hE, -⟩ := hoft 0
  obtain rfl := hE.silent hsil
  refine ⟨s₁, env, hE, fun k B => ?_⟩
  obtain ⟨m, hm, -, n, hmn, mt, hx, hs⟩ := hoft (max k B)
  exact ⟨n, Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) hm) hmn, mt, hx,
    hs.mono (Nat.le_trans (Nat.le_max_left _ _) hm)⟩

end Koan
