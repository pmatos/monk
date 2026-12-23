import Koan.Execution.CallbackFollowFrame

/-!
# The source's step at a guarded pair of frames

`Setting.stepFrame` follows the target's move from a guarded pair of frames,
case by case on the move (`Koan.Execution.CallbackFollowFrame`). A request
or a marked call that the target's branch answers is followed as one call
that returns; one that it never finishes, by the source's same request or
framed call.
-/

namespace Koan.CallbackWorld

open Memory CallInteraction

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d]
  [DialectCall d] [DialectEffects d] [DialectTrace d] [DialectValidation d]
  [TyRefinement d.Ty] [TyPointers d.Ty] {N : Type} [DecidableEq N]
  {lay : N → MemLayout} {names : Nat → N} {ρ : DialectEffects.Mem d → N} {items : RunItems}
  {surface : Surface d (DialectTrace.Event d) (DialectTrace.Answer d)} {access : Permissions d}
  {G : Guarded d N (unitsOf lay)} {atCall : ReplacedAt d N (unitsOf lay)}
  {gate : PhasesAt d N (unitsOf lay)} {src tgt : Module d} {rename : Func d → Func d}
  {eligible : Func d → Prop}

/-- At a guarded pair of frames, the source follows the target's move. -/
theorem Setting.stepFrame
    (hs : Setting lay names ρ items surface access G atCall gate src tgt rename eligible)
    {cs : Nat → CCfg d N (unitsOf lay)} {ts : Nat → List (Step (Acts d))} {Fs : Nat → Nat}
    {Ts : Nat → Nat → Option (Acts d)}
    (hmv : letI := markedOps (d := d) lay ρ items
      ∀ i, CCfg.Move (markedResponse (d := d) lay names surface access) tgt (cs i) (cs (i + 1))
        (ts i) (Fs i))
    (hshow : letI := markedOps (d := d) lay ρ items
      ∀ i, ∃ K, TShows (CCfg.exh (markedResponse (d := d) lay names surface access) tgt (cs i))
        (Ts i) K)
    (hcl : ∀ i, Stream.Closed (Ts i))
    (hcat : ∀ j m, Ts j = Stream.cat (Step.actsOf (TBranch.pre ts j m)) (Ts (j + m)))
    {j : Nat} {x : CCfg d N (unitsOf lay)} {f : Func d} {env' : Env d} {os : List (Operation d)}
    {s' : TraceState N (unitsOf lay)} (hj : cs j = .run f env' os s')
    (hg : CCfg.Guard G gate x (cs j)) (hx : Framed lay ρ items eligible x) :
    Followed lay names ρ items surface access G gate src tgt eligible cs ts Ts j x := by
  letI := markedOps (d := d) lay ρ items
  let response := markedResponse (d := d) lay names surface access
  have hcat1 : Ts j = Stream.cat (Step.actsOf (ts j)) (Ts (j + 1)) := by
    rw [hcat j 1, TBranch.pre_one]
  have hmvj := hmv j
  rw [hj] at hmvj hg
  cases hg with
  | run matched guarded =>
  rename_i f₀ env os₀ s
  obtain ⟨hf, hos, henv, hss⟩ := matched
  dsimp only at hf hos henv hss
  subst f₀ os₀
  have hguard : CCfg.Guard G gate (.run f env os s) (.run f env' os s') :=
    .run ⟨rfl, rfl, henv, hss⟩ guarded
  obtain ⟨helig, hord⟩ := hx f env os s rfl
  have lift : ∀ {t' : List (Step (Acts d))} {T₁ : Nat → Option (Acts d)},
      ts j = t' → T₁ = Ts (j + 1) →
      CCfg.Allows response src (.run f env os s) (Stream.cat (Step.actsOf t') T₁) →
      Followed lay names ρ items surface access G gate src tgt eligible cs ts Ts j
        (.run f env os s) := fun ht hT hal => .inl (by rw [hcat1, ht, ← hT]; exact hal)
  have showsNext : ∀ {c : CCfg d N (unitsOf lay)}, cs (j + 1) = c →
      ∃ K, TShows (CCfg.exh response tgt c) (Ts (j + 1)) K := fun h => h ▸ hshow (j + 1)
  generalize hc1 : cs (j + 1) = c1 at hmvj
  generalize htj : ts j = tj at hmvj
  generalize hFj : Fs j = Fj at hmvj
  have matchedOn : ∀ {c₁ : TCfg d N (unitsOf lay)} {env₁ os₁ s₁},
      CCfg.Guard G gate (.run c₁.f c₁.env c₁.os c₁.s) (.run f env₁ os₁ s₁) →
      Ordinary lay ρ items os₁ → Framed lay ρ items eligible (.run c₁.f c₁.env c₁.os c₁.s) := by
      intro c₁ env₁ os₁ s₁ hgd ho
      have hm := hgd.run_matched
      rw [show c₁.f = f from hm.f, show c₁.os = _ from hm.os]
      exact Framed.of_matched helig ho
  cases hmvj with
  | denote hreg hargs' hT hcn hx' hlen' =>
    rcases CCfg.Guard.stepDenote hs.guards.keeps
        ⟨hguard, fun h o' ho' hc' => by cases h; exact (hord o' ho').1 hc'⟩
        hreg hargs' hT hcn hx' hlen' (Ts (j + 1)) with hal | ⟨c₁, t, F, hnext, hgd, hact⟩
    · exact lift htj rfl hal
    · obtain ⟨H, hm⟩ := Next.moves hnext
      exact Followed.next hm (by rw [hc1]; exact hgd) (matchedOn hgd hord.tail)
        (Unfinished.run hc1) (htj ▸ hact)
  | goto hreg hargs' hT hos' hx' hj' hcn =>
    rcases CCfg.Guard.stepGoto hs.guards.keeps
        ⟨hguard, fun h o' ho' hc' => by cases h; exact (hord o' ho').1 hc'⟩
        hreg hargs' hT hos' hcn hx' hj' (Ts (j + 1)) with hal | ⟨c₁, t, F, hnext, hgd, hact⟩
    · exact lift htj rfl hal
    · obtain ⟨H, hm⟩ := Next.moves hnext
      obtain ⟨_, _, _, hb, _⟩ := Func.jump_eq_ok hj'
      have hfr : Framed lay ρ items eligible (.run c₁.f c₁.env c₁.os c₁.s) := by
        have hm₁ := hgd.run_matched
        rw [show c₁.f = f from hm₁.f, show c₁.os = _ from hm₁.os]
        exact hs.framed_block helig (Func.block?_some hb).1
      exact Followed.next hm (by rw [hc1]; exact hgd) hfr (Unfinished.run hc1) (htj ▸ hact)
  | enter hreg hargs' hT hcs hg' hen' hE' =>
    obtain ⟨K, hK⟩ := showsNext hc1
    rcases hs.guards.stepEnter lay names ρ items surface access hs.hooks hs.tables hs.boxes hs.admit
        hs.hone hguard (hord _ List.mem_cons_self).2 hreg hargs' hT hcs hg' hen' hE' hK
        (hcl (j + 1)) with hal | ⟨c₁, t, F, hmove, hgd, hact, hcalled⟩
    · exact lift htj rfl hal
    · exact Followed.next (.single hmove) (by rw [hc1]; exact hgd) (hs.framed_guard hgd hcalled hen')
        (Unfinished.run hc1) (htj ▸ hact)
  | tail hreg hargs' hT hos' hcs hg' hgr' hen' hE' =>
    obtain ⟨K, hK⟩ := showsNext hc1
    rcases hs.guards.stepTail lay names ρ items surface access hs.hooks hs.h293 hs.tables hs.boxes
        hs.hone hguard (hord _ List.mem_cons_self).2 hreg hargs' hT hos' hcs hg' hgr' hen'
        hE' hK
        (hcl (j + 1)) with hal | ⟨c₁, t, F, hmove, hgd, hact, hcalled⟩
    · exact lift htj rfl hal
    · exact Followed.next (.single hmove) (by rw [hc1]; exact hgd) (hs.framed_guard hgd hcalled hen')
        (Unfinished.run hc1) (htj ▸ hact)
  | @ret _ _ o os₁ _ s₁' s₂' args' δ sym ts₀ cargs' t₀' g' U k vs' t'' hreg hargs' hT hcs hg' hen' hty
      hlen =>
    have ret' : (dispatch response tgt U sym ts₀ cargs'.toDVals (returnTypes o.op) (siteAttrs o.op)).run s₁'
        (.ok (.ok (.ret (vs', k)), t'', s₂')) := by
      rw [dispatch_func _ _ hg']
      exact hen'
    rcases CCfg.Guard.stepReturned hs.guards.keeps hguard hs.admit
        (hord _ List.mem_cons_self).2 (hs.site hguard.run_guarded) hreg hargs' hT (hcs.at U) ret'
        hty hlen (Ts (j + 1)) with hal | ⟨c₁, t, F, hnext, hgd, hact⟩
    · exact lift htj rfl hal
    · obtain ⟨H, hm⟩ := Next.moves hnext
      exact Followed.next hm (by rw [hc1]; exact hgd) (matchedOn hgd hord.tail)
        (Unfinished.run hc1) (htj ▸ hact)
  | @frame _ _ o os₁ _ s₁' args' δ sym ts₀ cargs' t₀' e slots t₁' s₂' a' t₂' s₃' hreg hargs' hT hcs hg'
      hd' he' hmk hsl' ha' =>
    by_cases hH : ∃ m, CCfg.Answers response tgt (cs (j + 1)) (cs (j + 1 + m))
        (TBranch.pre ts (j + 1) m)
    · obtain ⟨m, hA⟩ := hH
      rw [hc1] at hA
      obtain ⟨vs, after, n, left, hcm, hty, hlen, hx⟩ := hA.exchange
      have ret' : (dispatch response tgt n sym ts₀ cargs'.toDVals (returnTypes o.op) (siteAttrs o.op)).run s₁'
          (.ok (.ok (.ret (vs, left)), (t₁' ++ t₂') ++ TBranch.pre ts (j + 1) m, after)) :=
        dispatch_framed response tgt hg' hd' he' hmk hsl' ha'
          (E := .ok (.ok (.ret (vs, left)), TBranch.pre ts (j + 1) m, after)) hx
      rcases CCfg.Guard.stepReturned hs.guards.keeps hguard hs.admit
          (hord _ List.mem_cons_self).2 (hs.site hguard.run_guarded) hreg hargs' hT (hcs.at n) ret'
          hty hlen (Ts (j + 1 + m)) with hal | ⟨c₁, t, F, hnext, hgd, hact⟩
      · refine .inl ?_
        rw [hcat j (m + 1), show j + (m + 1) = j + 1 + m by omega]
        rw [← List.append_assoc, ← htj] at hal
        exact hal
      · obtain ⟨H, hm⟩ := Next.moves hnext
        refine .inr ⟨_, t, H, j + 1 + m, by omega, hm, by rw [hcm]; exact hgd,
          matchedOn hgd hord.tail, Unfinished.run hcm, ?_⟩
        rw [show j + 1 + m - j = m + 1 by omega]
        rw [← List.append_assoc, ← htj] at hact
        exact hact
    · rcases hs.guards.stepFrame lay names ρ items surface access hs.tables hs.decs hs.admit hs.externs
          hguard (hord _ List.mem_cons_self).2 hreg hargs' hT hcs hg' hd' he' hmk hsl' ha' (Ts (j + 1)) with
        hal | ⟨c₁, t, F, hmove, hgd, hact⟩
      · exact lift htj rfl hal
      · have hfr : Framed lay ρ items eligible c₁ := by
          cases hgd
          exact Framed.framed
        exact Followed.next (.single hmove) (by rw [hc1]; exact hgd) hfr
          hH (htj ▸ hact)
  | @request _ _ o os₁ _ s₁' args' δ sym ts₀ cargs' t₀' hreg hargs' hT hcs hg' hd' hm' =>
    by_cases hH : ∃ m, CCfg.Answers response tgt (cs (j + 1)) (cs (j + 1 + m))
        (TBranch.pre ts (j + 1) m)
    · obtain ⟨m, hA⟩ := hH
      rw [hc1] at hA
      obtain ⟨vs, after, n, left, hcm, hty, hlen, hx⟩ := hA.exchange
      have ret' : (dispatch response tgt n sym ts₀ cargs'.toDVals (returnTypes o.op) (siteAttrs o.op)).run s₁'
          (.ok (.ok (.ret (vs, left)), TBranch.pre ts (j + 1) m, after)) := by
        rw [dispatch_decl _ _ hg' hd' hm']
        exact hx
      rcases CCfg.Guard.stepReturned hs.guards.keeps hguard hs.admit
          (hord _ List.mem_cons_self).2 (hs.site hguard.run_guarded) hreg hargs' hT (hcs.at n) ret'
          hty hlen (Ts (j + 1 + m)) with hal | ⟨c₁, t, F, hnext, hgd, hact⟩
      · refine .inl ?_
        rw [hcat j (m + 1), show j + (m + 1) = j + 1 + m by omega]
        rw [← htj] at hal
        exact hal
      · obtain ⟨H, hm⟩ := Next.moves hnext
        refine .inr ⟨_, t, H, j + 1 + m, by omega, hm, by rw [hcm]; exact hgd,
          matchedOn hgd hord.tail, Unfinished.run hcm, ?_⟩
        rw [show j + 1 + m - j = m + 1 by omega]
        rw [← htj] at hact
        exact hact
    · rcases hs.guards.stepRequest lay names ρ items surface access hs.tables hs.decs hs.admit hguard
          (hord _ List.mem_cons_self).2 hreg hargs' hT hcs hg' hd'
          hs.externs hm' (Ts (j + 1)) with
        hal | ⟨c₁, t, F, hmove, hgd, hact⟩
      · exact lift htj rfl hal
      · have hfr : Framed lay ρ items eligible c₁ := by
          cases hgd
          exact Framed.wait
        exact Followed.next (.single hmove) (by rw [hc1]; exact hgd) hfr
          hH (htj ▸ hact)

end Koan.CallbackWorld
