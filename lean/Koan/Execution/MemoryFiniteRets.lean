import Koan.Execution.MemoryCallPlaces

/-!
# Runs of ops of finitely many outcomes

When every op that runs by its own rule has finitely many outcomes, a run of
ops with memory at one budget returns finitely many things, calls, tail
calls and recursion included: each step goes on in finitely many ways, a
callee returns finitely many things at a smaller budget, and the rest of
the run has a smaller budget too. A tail call's callee receives finitely many
arguments, runs at most at the budget its op leaves, and its returns end
the run. The proof is by strong
induction on the budget, following the ways a step goes on.
-/

namespace Koan

open SetM Memory

variable {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem]
  {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d (StateT (Memories Mem unit) SetM)]

namespace HooksFinite

variable (hk : HooksFinite (Memories Mem unit) d)
include hk

omit [DecidableEq Mem] [DecidableEq d.Ty] [DialectCall d] in
/-- Making a call's result slots has finitely many outcomes. -/
theorem resultSlots : ∀ (ass : List (List Attr)) (ts : List d.Ty),
    FinitelyMany (Koan.resultSlots (m := StateT (Memories Mem unit) SetM) ass ts)
  | as :: ass, t :: ts => by
    simp only [Koan.resultSlots]
    exact FinitelyMany.bind (hk.1 as t) fun _ =>
      FinitelyMany.bind (resultSlots ass ts) fun _ => FinitelyMany.pure _
  | [], _ => FinitelyMany.pure _
  | _ :: _, [] => FinitelyMany.pure _

omit [DecidableEq Mem] [DecidableEq d.Ty] [DialectCall d] in
/-- Giving a callee its arguments has finitely many outcomes. -/
theorem enterArgs : ∀ (ass : List (List Attr)) (vs : List (DVal d)),
    FinitelyMany (Koan.enterArgs (m := StateT (Memories Mem unit) SetM) ass vs)
  | as :: ass, ⟨t, x⟩ :: vs => by
    simp only [Koan.enterArgs]
    exact FinitelyMany.bind (hk.2.1 as t x) fun _ =>
      FinitelyMany.bind (enterArgs ass vs) fun _ => FinitelyMany.pure _
  | [], _ => FinitelyMany.pure _
  | _ :: _, [] => FinitelyMany.pure _

omit [DecidableEq Mem] [DialectCall d] in
/-- Giving a call its results has finitely many outcomes. -/
theorem leaveResults : ∀ (ass : List (List Attr)) (slots : List (Option (DVal d)))
    (vs : List (DVal d)),
    FinitelyMany (Koan.leaveResults (m := StateT (Memories Mem unit) SetM) ass slots vs)
  | as :: ass, slots, ⟨t, x⟩ :: vs => by
    simp only [Koan.leaveResults]
    exact FinitelyMany.bind (hk.2.2 as t _ x) fun _ =>
      FinitelyMany.bind (leaveResults ass slots.tail vs) fun _ => FinitelyMany.pure _
  | [], _, _ => FinitelyMany.pure _
  | _ :: _, _, [] => FinitelyMany.pure _

end HooksFinite

/-- A call at one budget returns finitely many things, from given memories,
when its hooks have finitely many outcomes and its callee's ops return
finitely many things, from any environment and memories. -/
theorem Func.memCall_finitelyManyRets_of (hk : HooksFinite (Memories Mem unit) d) {M : Module d}
    {n : Nat} {g : Func d} {body : List (Operation d)}
    (h : ∀ (env : Env d) (S : Memories Mem unit), FinitelyManyRets (Func.memOps M n g env body S))
    (args : List (DVal d)) (S : Memories Mem unit) :
    FinitelyManyRets (Func.memCall M n g args body S) := by
  obtain ⟨LS, hLS⟩ := hk.resultSlots g.resultAttrsAll g.results S
  obtain ⟨C, hC⟩ := List.exists_cover (L := LS) (P := fun p b =>
      ∃ a vs, enterArgs (m := StateT (Memories Mem unit) SetM) g.paramAttrsAll args p.2.enter
          (.ok a) ∧
        (Func.memOps M n g (g.bindParams a.1) body a.2).run (.ok (.ok (.ret vs))) ∧
        ∃ w, leaveResults (m := StateT (Memories Mem unit) SetM) g.resultAttrsAll p.1 vs.1.1
          vs.1.2 (.ok w) ∧ b = ((w.1, w.2.exit), vs.2))
    fun p _ => by
      obtain ⟨LA, hLA⟩ := hk.enterArgs g.paramAttrsAll args p.2.enter
      obtain ⟨LV, hLV⟩ := List.exists_cover (L := LA)
        (P := fun (a : List (DVal d) × Memories Mem unit)
            (vs : (List (DVal d) × Memories Mem unit) × Nat) =>
          (Func.memOps M n g (g.bindParams a.1) body a.2).run (.ok (.ok (.ret vs))))
        fun a _ => h (g.bindParams a.1) a.2
      obtain ⟨LW, hLW⟩ := List.exists_cover (L := LV) (P := fun vs b =>
        ∃ w, leaveResults (m := StateT (Memories Mem unit) SetM) g.resultAttrsAll p.1 vs.1.1
          vs.1.2 (.ok w) ∧ b = ((w.1, w.2.exit), vs.2))
        fun vs _ => by
          obtain ⟨L, hL⟩ := hk.leaveResults g.resultAttrsAll p.1 vs.1.1 vs.1.2
          exact ⟨L.map fun w => ((w.1, w.2.exit), vs.2), fun b ⟨w, hw, hb⟩ =>
            hb ▸ List.mem_map.2 ⟨w, hL _ hw, rfl⟩⟩
      exact ⟨LW, fun b ⟨a, vs, ha, hv, hw⟩ => hLW vs (hLV a (hLA _ ha) vs hv) b hw⟩
  refine ⟨C, fun b hb => ?_⟩
  cases Func.memCall_iff.1 hb with
  | body _ _ _ hne => exact absurd rfl (hne b)
  | ret hs he hr hc => exact hC _ (hLS _ hs) _ ⟨_, _, he, hr, _, hc, rfl⟩

/-- A tail call at one budget returns finitely many things, from given
memories, when its hooks have finitely many outcomes and its callee's ops
return finitely many things, from any environment and memories. -/
theorem Func.memTail_finitelyManyRets_of (hk : HooksFinite (Memories Mem unit) d) {M : Module d}
    {n : Nat} {g : Func d} {body : List (Operation d)}
    (h : ∀ (env : Env d) (S : Memories Mem unit), FinitelyManyRets (Func.memOps M n g env body S))
    (args : List (DVal d)) (S : Memories Mem unit) :
    FinitelyManyRets (Func.memTail M n g args body S) := by
  obtain ⟨LA, hLA⟩ := hk.enterArgs g.paramAttrsAll args S.exit.enter
  obtain ⟨LV, hLV⟩ := List.exists_cover (L := LA)
    (P := fun (a : List (DVal d) × Memories Mem unit)
        (vs : (List (DVal d) × Memories Mem unit) × Nat) =>
      (Func.memOps M n g (g.bindParams a.1) body a.2).run (.ok (.ok (.ret vs))))
    fun a _ => h (g.bindParams a.1) a.2
  refine ⟨LV, fun b hb => ?_⟩
  rcases Func.memTail_iff.1 hb with ⟨_, _, hE⟩ | ⟨a, S₂, he, hr⟩
  · cases hE
  · exact hLV (a, S₂) (hLA _ he) b hr

/-- A run of ops with memory at one budget returns finitely many things,
from any environment and memories, calls and recursion included, when every
op that runs by its own rule has finitely many outcomes. -/
theorem Func.memOps_finitelyManyRets (hfin : OpsFinite d Mem unit) (M : Module d) (n : Nat) :
    ∀ (f : Func d) (env : Env d) (os : List (Operation d)) (S : Memories Mem unit),
      FinitelyManyRets (Func.memOps M n f env os S) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro f env os S
    match n, os with
    | 0, _ => exact ⟨[], fun _ h => nomatch Func.run_memOps_zero.1 h⟩
    | n + 1, [] => exact ⟨[], fun _ h => absurd h (Func.run_memOps_nil (fun _ h => nomatch h))⟩
    | n + 1, o :: os =>
      have ihn := ih n (Nat.lt_succ_self n)
      have path := fun {b} (h : (Func.memOps M (n + 1) f env (o :: os) S).run (.ok (.ok (.ret b)))) =>
        (Func.memStepPath_iff (e := .ok (.ok (.ret b))) (fun _ h => nomatch h)).1 h
      cases hargs : env.operands (sig o.op) o.operands with
      | error _ =>
        refine ⟨[], fun b h => ?_⟩
        cases path h <;> simp_all
      | ok args =>
        have same : ∀ {a}, env.operands (sig o.op) o.operands = .ok a → a = args :=
          fun h => Except.ok.inj (h.symm.trans hargs)
        by_cases hT : isTerminator o.op = true
        · obtain ⟨LE, hLE⟩ : ∃ LE : List (Exit × Memories Mem unit), callee? o.op = none →
              ∀ x, DialectDenote.exit (m := StateT (Memories Mem unit) SetM) o.op args S (.ok x) →
                x ∈ LE := by
            cases hc : callee? o.op with
            | none =>
              obtain ⟨LE, hLE⟩ := (hfin.1 o.op hc args).2 hT S
              exact ⟨LE, fun _ => hLE⟩
            | some _ => exact ⟨[], fun h => nomatch h⟩
          obtain ⟨C, hC⟩ := List.exists_cover (P := fun (p : Exit × Memories Mem unit) b =>
            ∃ i blk env₁, p.1 = .goto i ∧ f.jump env o.succs i = .ok (blk, env₁) ∧
              (Func.memOps M n f env₁ blk.body p.2).run (.ok (.ok (.ret b)))) (L := LE)
            fun ⟨x, S'⟩ _ => by
              cases x with
              | ret => exact ⟨[], fun _ ⟨_, _, _, h, _⟩ => nomatch h⟩
              | goto i =>
                cases hj : f.jump env o.succs i with
                | error _ => exact ⟨[], fun _ ⟨_, _, _, hi, h, _⟩ => by cases hi; simp_all⟩
                | ok p =>
                  obtain ⟨C, hC⟩ := ihn f p.2 p.1.body S'
                  refine ⟨C, fun b ⟨i', blk, env₁, hi, h, hb⟩ => ?_⟩
                  cases hi
                  rw [hj] at h
                  cases h
                  exact hC b hb
          obtain ⟨Tt, hTt⟩ := Func.MemTailsAt.cover hfin M f o args S
          obtain ⟨C₂, hC₂⟩ := List.exists_cover (L := Tt) (P := fun t b =>
              ∃ g p, M.func? t.1 = some g ∧ g.enter t.2.1 = .ok p ∧
                (Func.memTail M (n - t.2.2.1) g t.2.1 p.1 t.2.2.2).run (.ok (.ok (.ret b))))
            fun t _ => by
              have hn' : n - t.2.2.1 ≤ n := Nat.sub_le _ _
              cases hg : M.func? t.1 with
              | none => exact ⟨[], fun _ ⟨_, _, h, _⟩ => by simp_all⟩
              | some g =>
              cases hen : g.enter t.2.1 with
              | error _ => exact ⟨[], fun _ ⟨_, _, h, h', _⟩ => by simp_all⟩
              | ok p =>
              obtain ⟨LC, hLC⟩ := Func.memTail_finitelyManyRets_of hfin.2.2
                (fun env S => ih _ (Nat.lt_succ_of_le hn') g env p.1 S) t.2.1 t.2.2.2
              refine ⟨LC, fun b ⟨g', p', hg', hen', hx⟩ => ?_⟩
              cases hg'
              rw [hen] at hen'
              cases hen'
              exact hLC _ hx
          refine ⟨LE.map (fun p => ((args.toDVals, p.2), n)) ++ C ++ C₂, fun b h => ?_⟩
          cases path h with
          | ret _ hargs' _ _ hx _ hc =>
            cases same hargs'
            exact List.mem_append_left _
              (List.mem_append_left _ (List.mem_map.2 ⟨_, hLE hc _ hx, rfl⟩))
          | goto _ hargs' _ _ hx hj h hc =>
            cases same hargs'
            exact List.mem_append_left _ (List.mem_append_right _ (hC _ (hLE hc _ hx) b
              ⟨_, _, _, rfl, hj, h⟩))
          | @tail _ _ _ _ _ _ _ _ _ _ _ hargs' _ _ ht hg' _ hen' hx =>
            cases same hargs'
            have hn : n - (n - _) = _ := Nat.sub_sub_self ht.le.1
            refine List.mem_append_right _ (hC₂ _ (hTt _ _ _ _ _ _ ht) b ⟨_, _, hg', hen', ?_⟩)
            dsimp only
            rw [hn]
            exact hx
          | denote _ _ hT' => exact absurd hT (by simp [hT'])
          | callRet _ _ hT' => exact absurd hT (by simp [hT'])
        cases hc : callee? o.op with
        | none =>
          have hT' : isTerminator o.op = false := by simpa using hT
          obtain ⟨LD, hLD⟩ := (hfin.1 o.op hc args).1 hT' S
          obtain ⟨C, hC⟩ := List.exists_cover (L := LD) (P := fun p b =>
            (o.results.map (·.1)).length = p.1.toDVals.length ∧
              (Func.memOps M n f ((o.results.map (·.1)).zip p.1.toDVals ++ env) os p.2).run
                (.ok (.ok (.ret b))))
            fun p _ => by
              obtain ⟨C, hC⟩ := ihn f ((o.results.map (·.1)).zip p.1.toDVals ++ env) os p.2
              exact ⟨C, fun b h => hC b h.2⟩
          refine ⟨C, fun b h => ?_⟩
          cases path h with
          | ret _ _ hT' => exact absurd hT' hT
          | goto _ _ hT' => exact absurd hT' hT
          | tail _ _ hT' => exact absurd hT' hT
          | denote _ hargs' _ _ hx hlen h =>
            cases same hargs'
            exact hC _ (hLD _ hx) b ⟨hlen, h⟩
          | callRet _ _ _ hc' => cases hc' <;> simp_all
        | some c =>
          obtain ⟨T, hTc⟩ := Func.MemCallsAt.cover hfin M o args S
          obtain ⟨C, hC⟩ := List.exists_cover (L := T) (P := fun t b =>
              ∃ g p r, M.func? t.1 = some g ∧ g.enter t.2.1 = .ok p ∧
                (Func.memCall M (n - t.2.2.1) g t.2.1 p.1 t.2.2.2).run (.ok (.ok (.ret r))) ∧
                (Func.memOps M (min r.2 (n - t.2.2.1)) f ((o.results.map (·.1)).zip r.1.1 ++ env)
                  os r.1.2).run (.ok (.ok (.ret b))))
            fun t _ => by
              have hn' : n - t.2.2.1 ≤ n := Nat.sub_le _ _
              cases hg : M.func? t.1 with
              | none => exact ⟨[], fun _ ⟨_, _, _, h, _⟩ => by simp_all⟩
              | some g =>
              cases hen : g.enter t.2.1 with
              | error _ => exact ⟨[], fun _ ⟨_, _, _, h, h', _⟩ => by simp_all⟩
              | ok p =>
              obtain ⟨LC, hLC⟩ := Func.memCall_finitelyManyRets_of hfin.2.2
                (fun env S => ih _ (Nat.lt_succ_of_le hn') g env p.1 S) t.2.1 t.2.2.2
              obtain ⟨C, hC⟩ := List.exists_cover (L := LC) (P := fun (r : (List (DVal d) ×
                  Memories Mem unit) × Nat) b =>
                (Func.memOps M (min r.2 (n - t.2.2.1)) f ((o.results.map (·.1)).zip r.1.1 ++ env) os
                  r.1.2).run (.ok (.ok (.ret b))))
                fun r _ => ih (min r.2 (n - t.2.2.1))
                  (Nat.lt_succ_of_le (Nat.le_trans (Nat.min_le_right _ _) hn')) f _ os _
              refine ⟨C, fun b ⟨g', p', r, hg', hen', hx, h⟩ => ?_⟩
              cases hg'
              rw [hen] at hen'
              cases hen'
              exact hC _ (hLC _ hx) b h
          refine ⟨C, fun b h => ?_⟩
          cases path h with
          | ret _ _ hT' => exact absurd hT' hT
          | goto _ _ hT' => exact absurd hT' hT
          | tail _ _ hT' => exact absurd hT' hT
          | denote _ _ _ hc' => simp_all
          | @callRet _ _ _ _ _ _ _ _ _ vs S' k _ _ hargs' _ hc' hg' hen' hx _ _ h =>
            cases same hargs'
            have hn : n - (n - _) = _ := Nat.sub_sub_self hc'.le.1
            refine hC _ (hTc _ _ _ _ _ _ hc') b ⟨_, _, ((vs, S'), k), hg', hen', ?_, ?_⟩ <;>
              dsimp only <;> rw [hn]
            · exact hx
            · exact h

/-- A call at one budget returns finitely many things, from
any memories, when every op that runs by its own rule has finitely many
outcomes. -/
theorem Func.memCall_finitelyManyRets (hfin : OpsFinite d Mem unit) (M : Module d) (n : Nat)
    (g : Func d) (args : List (DVal d)) (body : List (Operation d)) (S : Memories Mem unit) :
    FinitelyManyRets (Func.memCall M n g args body S) :=
  Func.memCall_finitelyManyRets_of hfin.2.2
    (fun env S => Func.memOps_finitelyManyRets hfin M n g env body S) args S

end Koan
