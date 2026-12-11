import Koan.Execution.MemoryFree
import Koan.Execution.PlaceCalls
import Koan.Execution.SummarySound
import Koan.Execution.MemoryReplace
import Koan.Execution.Replace

/-!
# Runs that touch no memory

Congruence in the callee with memory asks for a budget past which no run of
the new callee from any memories runs out of fuel unless it diverges (the
section on replacing a callee, with memory). A callee whose effects include
no memory read, write or allocation needs none: its runs do not depend on
the memories, so finitely many argument vectors give the budget, as they do
for runs in the set monad. The human ruled so on pmatos/funk#373 on 2026-11-13
(`docs/decisions/semantics-refinement.md#refinement-with-memory`). Since
[#214](https://github.com/pmatos/funk/issues/214), no budget is needed when
every op has finitely many outcomes (the section on congruence in the
callee with ops of finitely many outcomes), and the core uses that. This
form asks no finitely many outcomes, so it stays for a dialect whose ops
may have infinitely many.

When the ops of a dialect ignore the memories where they touch none (the
section on touching no memory), every run of a function that reaches no
memory ignores the memories, calls and recursion included: each
way it ends from some memories, it ends from any others, with those others
in place of the memories it returns, which are the ones it started from.
The proof follows a run with memory op by op, by induction on its fuel, as
the soundness of summaries does. An op that runs by its own rule declares
no memory effect, since its function reaches no memory, so it ignores the
memories. A call runs its callee, which reaches nothing that its caller
does not, from the caller's memories with a frame entered; the callee returns them as
they were, and leaving the frame gives back the caller's memories. A tail
call runs its callee from the caller's memories with its frame left and a
fresh one entered, which are the caller's when they are settled, as they
are in a frame a call enters, and its callee receives its arguments there
as a call's does: the frame of a function that reaches no
memory holds no allocation.

So such a function runs out of fuel from some memories exactly when it does
from any others, at the same budget, and finitely many argument vectors
bound its runs from given memories. Its runs from given memories are its
runs with memory: each way a run with memory ends, the run from any memories
ends the same way, with those memories.

Congruence in the callee for a dialect lawful in its monotonicity then
holds with no budget, for a callee with finitely many argument vectors
whose new body, in the new module, reaches no memory. When the old callee
reaches no memory too, refinement of their
runs with memory is refinement of their runs from given memories, so the
hypothesis can be stated over the runs with memory, as it was over the runs
in the set monad.
-/

namespace Koan

open SetM Memory

variable {d : Dialect} [DialectSignature d] [DialectCall d] [DialectEffects d]

/-! # Runs that ignore the memories -/

section

variable {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem] [TyDenote d.Ty] [DecidableEq d.Ty]
  [DialectDenote d (StateT (Memories Mem unit) SetM)] {M : Module d}

/-- A tail call ignores the memories, from settled ones, when each place of
its callee's parameters touches none and the run of its callee's ops
ignores them: leaving the caller's frame and entering a fresh one gives
back settled memories, the callee receives its arguments there whatever
they are, and the callee keeps that frame. -/
theorem Func.memTail_ignoresMemory (hp : PlacesIgnoreMemory d Mem unit) {n : Nat} {g : Func d}
    {args : List (DVal d)} {genv : Env d} {body : List (Operation d)}
    (hsig : g.signatureEffects.TouchesNoMemory) (hen : g.enter args = .ok (body, genv))
    {S T : Memories Mem unit} (hS : S.Settled) (hT : T.Settled)
    (hops : ∀ (args' : List (DVal d)) e, Ev.NotStuck e →
      (Func.memOps M n g (g.bindParams args') body S).run e →
      e.mapRet (atMemSteps S) = e ∧
        (Func.memOps M n g (g.bindParams args') body T).run (e.mapRet (atMemSteps T)))
    {e : Ev (Except Stuck (Result ((List (DVal d) × Memories Mem unit) × Nat)))}
    (hne : Ev.NotStuck e) (h : (Func.memTail M n g args body S).run e) :
    e.mapRet (atMemSteps S) = e ∧ (Func.memTail M n g args body T).run (e.mapRet (atMemSteps T)) := by
  obtain ⟨_, _, _, hty, _⟩ := Func.enter_eq_ok hen
  have hpar : (signatureEffectsOf (d := d) g.paramAttrsAll (args.map (·.1))).TouchesNoMemory := by
    rw [hty]; exact Func.signatureEffects_param_noMemory hsig
  have henter := enterArgs_ignoresMemory hp g.paramAttrsAll args hpar
  have hS' : S.exit.enter = S := hS
  have hT' : T.exit.enter = T := hT
  rcases Func.memTail_iff.1 h with ⟨r, he, rfl⟩ | ⟨a, S₂, he, hr⟩
  · exact ⟨rfl, Func.memTail_iff.2 (.inl ⟨r, henter.1 _ r he _, rfl⟩)⟩
  rw [hS'] at he
  obtain ⟨rfl, eT⟩ := henter.2 S a S₂ he
  obtain ⟨h1, h2⟩ := hops a e hne hr
  exact ⟨h1, Func.memTail_iff.2 (.inr ⟨a, T, hT' ▸ eT T, h2⟩)⟩

/-- Every run with memory of ops of a function of `M` that reaches no
memory ignores the memories, from any of its ops on, at any budget: each
way it ends from `S`, it ends from `T` too, with `T` in place of the
memories it returns, which are `S`, when both are settled, as they are
in a frame a call enters. It asks that each op that runs by its own rule
and declares no memory effect ignore the memories. -/
theorem Module.memOps_ignoresMemory
    (hp : PlacesIgnoreMemory d Mem unit)
    (hfree : OpsIgnoreMemory d Mem unit)
    (n : Nat) :
    ∀ (s : Name) (f : Func d) (env : Env d) (os : List (Operation d)) (S T : Memories Mem unit)
      (e : Ev (Except Stuck (Result ((List (DVal d) × Memories Mem unit) × Nat)))),
      M.func? s = some f → M.table.ReachesNoMemory s →
      (∀ o ∈ os, ∃ b ∈ f.blocks, o ∈ b.body) → S.Settled → T.Settled → Ev.NotStuck e →
      (Func.memOps M n f env os S).run e →
      e.mapRet (atMemSteps S) = e ∧ (Func.memOps M n f env os T).run (e.mapRet (atMemSteps T)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro s f env os S T e hf hs hos hSs hTs hne h
  cases n with
  | zero =>
    obtain rfl := Func.run_memOps_zero.1 h
    exact ⟨rfl, Func.run_memOps_zero.2 rfl⟩
  | succ n =>
  cases os with
  | nil => exact absurd h (Func.run_memOps_nil hne)
  | cons o os =>
  obtain ⟨b, hb, ho⟩ := hos o List.mem_cons_self
  have hown : (effects o.op).TouchesNoMemory := hs.own hf (Func.mem_allOps hb ho)
  have htail : ∀ o' ∈ os, ∃ b ∈ f.blocks, o' ∈ b.body :=
    fun o' h' => hos o' (List.mem_cons_of_mem _ h')
  have hneT := hne.mapRet (g := atMemSteps T)
  have calls : ∀ {c : Name} {ts : List d.Ty} {cargs : HVector toType ts} {args n' S₁},
      Func.MemCallsAt M o args S n c ts cargs n' S₁ →
        S₁ = S ∧ Func.MemCallsAt M o args T n c ts cargs n' T :=
    fun hc => by
      cases hc with
      | fixed hc => exact ⟨rfl, .fixed hc⟩
      | picked hc hs =>
        obtain ⟨rfl, hs'⟩ := (hfree.2 o.op hc hown _ _).2 S _ _ hs
        exact ⟨rfl, .picked hc (hs' T)⟩
  have tails : ∀ {c : Name} {ts : List d.Ty} {cargs : HVector toType ts} {args n' S₁},
      Func.MemTailsAt M f o args S n c ts cargs n' S₁ →
        S₁ = S ∧ Func.MemTailsAt M f o args T n c ts cargs n' T :=
    fun ht => by
      cases ht with
      | fixed hc => exact ⟨rfl, .fixed hc⟩
      | picked hc hs =>
        obtain ⟨rfl, hs'⟩ := (hfree.2 o.op hc hown _ _).2 S _ _ hs
        exact ⟨rfl, .picked hc (hs' T)⟩
  have callee : ∀ {c : Name} {ts : List d.Ty} {cargs : HVector toType ts} {args n' S₁}
      {g : Func d} {genv body} {e'}, Func.MemCallsAt M o args S n c ts cargs n' S₁ →
      isTerminator o.op = false → M.func? c = some g → g.enter cargs.toDVals = .ok (body, genv) →
      Ev.NotStuck e' → (Func.memCall M n' g cargs.toDVals body S₁).run e' →
      e'.mapRet (atMemSteps S₁) = e' ∧
        (Func.memCall M n' g cargs.toDVals body T).run (e'.mapRet (atMemSteps T)) :=
    fun {c ts cargs args n' S₁ g genv body e'} hc hT hg hen hne' hx => by
      have hg' : M.table.func? c = some g := hg
      have hcs : M.table.ReachesNoMemory c := by
        cases hc with
        | fixed hc =>
          exact hs.callee hf (Func.mem_allOps hb ho) (Operation.call?_of hc) (by simp [hg'])
        | picked hc _ =>
          exact hs.picked hf (Func.mem_allOps hb ho) (by simp [Operation.picks, hc]) c
      exact Func.memCall_ignoresMemory (S := S₁) hp (hcs.places hg') hen
        (fun args' vs k S'' hr => Func.memOps_returns M n' g (g.bindParams args') body hr)
        (fun args' e'' hne'' h'' => ih _ (Nat.lt_succ_of_le hc.le.1) c g (g.bindParams args') body
          S₁.enter T.enter e'' hg hcs (Func.enter_ops hen).1
          (Memories.settled_enter _) (Memories.settled_enter _) hne'' h'') hne' hx
  cases (Func.memStepPath_iff hne).1 h with
  | exitUB hreg hargs hT hos' hx hc =>
    exact ⟨rfl, (Func.memStepPath_iff hneT).2
      (.exitUB hreg hargs hT hos' (((hfree.1 o.op hc hown _).2 hT).1 S _ hx T) hc)⟩
  | ret hreg hargs hT hos' hx hres hc =>
    obtain ⟨rfl, hx'⟩ := ((hfree.1 o.op hc hown _).2 hT).2 S _ _ hx
    exact ⟨rfl, (Func.memStepPath_iff hneT).2 (.ret hreg hargs hT hos' (hx' T) hres hc)⟩
  | goto hreg hargs hT hos' hx hj hrun hc =>
    obtain ⟨rfl, hx'⟩ := ((hfree.1 o.op hc hown _).2 hT).2 S _ _ hx
    obtain ⟨_, _, _, hblk, -⟩ := Func.jump_eq_ok hj
    obtain ⟨h1, h2⟩ := ih n (Nat.lt_succ_self n) s f _ _ _ T e hf hs
      (fun o' h' => ⟨_, (Func.block?_some hblk).1, h'⟩) hSs hTs hne hrun
    exact ⟨h1, (Func.memStepPath_iff hneT).2 (.goto hreg hargs hT hos' (hx' T) hj h2 hc)⟩
  | @tail _ c _ _ _ _ g _ _ _ hreg hargs hT hos' ht hg hgr hen hx =>
    obtain ⟨rfl, htT⟩ := tails ht
    have hg' : M.table.func? c = some g := hg
    have hcs : M.table.ReachesNoMemory c := by
      cases ht with
      | fixed hc =>
        exact hs.callee hf (Func.mem_allOps hb ho) (Operation.call?_of hc) (by simp [hg'])
      | picked hc _ => exact hs.picked hf (Func.mem_allOps hb ho) (by simp [Operation.picks, hc]) c
    obtain ⟨h1, hx'⟩ := Func.memTail_ignoresMemory hp (hcs.places hg') hen hSs hTs
      (fun args' e'' hne'' h'' => ih _ (Nat.lt_succ_of_le ht.le.1) c g (g.bindParams args') _ _ _
        e'' hg hcs (Func.enter_ops hen).1 hSs hTs hne'' h'') hne hx
    exact ⟨h1, (Func.memStepPath_iff hneT).2 (.tail hreg hargs hT hos' htT hg hgr hen hx')⟩
  | tailPickUB hreg hargs hT hos' hc hx =>
    exact ⟨rfl, (Func.memStepPath_iff hneT).2
      (.tailPickUB hreg hargs hT hos' hc ((hfree.2 o.op hc hown _ _).1 S _ hx T))⟩
  | tailPickExh hreg hargs hT hos' hc hs' hn =>
    obtain ⟨rfl, hs''⟩ := (hfree.2 o.op hc hown _ _).2 S _ _ hs'
    exact ⟨rfl, (Func.memStepPath_iff hneT).2 (.tailPickExh hreg hargs hT hos' hc (hs'' T) hn)⟩
  | denoteUB hreg hargs hT hc hx =>
    exact ⟨rfl, (Func.memStepPath_iff hneT).2
      (.denoteUB hreg hargs hT hc (((hfree.1 o.op hc hown _).1 hT).1 S _ hx T))⟩
  | denote hreg hargs hT hc hx hlen hrun =>
    obtain ⟨rfl, hx'⟩ := ((hfree.1 o.op hc hown _).1 hT).2 S _ _ hx
    obtain ⟨h1, h2⟩ := ih n (Nat.lt_succ_self n) s f _ os _ T e hf hs htail hSs hTs hne hrun
    exact ⟨h1, (Func.memStepPath_iff hneT).2 (.denote hreg hargs hT hc (hx' T) hlen h2)⟩
  | callUB hreg hargs hT hc hg hen hx =>
    have hx' := (callee hc hT hg hen (Ev.notStuck_ub _) hx).2
    obtain ⟨rfl, hcT⟩ := calls hc
    exact ⟨rfl, (Func.memStepPath_iff hneT).2 (.callUB hreg hargs hT hcT hg hen hx')⟩
  | callExh hreg hargs hT hc hg hen hx =>
    have hx' := (callee hc hT hg hen (Ev.notStuck_ok _) hx).2
    obtain ⟨rfl, hcT⟩ := calls hc
    exact ⟨rfl, (Func.memStepPath_iff hneT).2 (.callExh hreg hargs hT hcT hg hen hx')⟩
  | callRet hreg hargs hT hc hg hen hx hty hlen hrun =>
    obtain ⟨h1, hx'⟩ := callee hc hT hg hen (Ev.notStuck_ok _) hx
    obtain ⟨rfl, hcT⟩ := calls hc
    simp only [Ev.mapRet, atMemSteps, Ev.ok.injEq, Except.ok.injEq, Result.ret.injEq,
      Prod.mk.injEq, true_and, and_true] at h1
    subst h1
    obtain ⟨h1, h2⟩ := ih _ (Nat.lt_succ_of_le (Nat.le_trans (Nat.min_le_right _ _) hc.le.1)) s f
      _ os _ T e hf hs htail hSs hTs hne hrun
    exact ⟨h1, (Func.memStepPath_iff hneT).2 (.callRet hreg hargs hT hcT hg hen hx' hty hlen h2)⟩
  | extUB hreg hargs hT hc hg hd =>
    obtain ⟨rfl, hcT⟩ := calls hc
    exact ⟨rfl, (Func.memStepPath_iff hneT).2 (.extUB hreg hargs hT hcT hg hd)⟩
  | pickUB hreg hargs hT hc hx =>
    exact ⟨rfl, (Func.memStepPath_iff hneT).2
      (.pickUB hreg hargs hT hc ((hfree.2 o.op hc hown _ _).1 S _ hx T))⟩
  | pickExh hreg hargs hT hc hs' hn =>
    obtain ⟨rfl, hs''⟩ := (hfree.2 o.op hc hown _ _).2 S _ _ hs'
    exact ⟨rfl, (Func.memStepPath_iff hneT).2 (.pickExh hreg hargs hT hc (hs'' T) hn)⟩

/-- Every run from given memories of a function of `M` that reaches no
memory ignores the memories: each way it ends from `S`, it ends from `T`
too, with `T` in place of the memories it returns, which are `S`. -/
theorem Func.memRunsFrom_ignoresMemory
    (hp : PlacesIgnoreMemory d Mem unit)
    (hfree : OpsIgnoreMemory d Mem unit)
    {s : Name} {f : Func d} (hf : M.func? s = some f) (hs : M.table.ReachesNoMemory s)
    (a : HVector toType (f.params.map (·.2))) (S T : Memories Mem unit) (n : Nat)
    {x : Ev (Except Stuck (Result (List (DVal d) × Memories Mem unit)))} (hne : Ev.NotStuck x)
    (h : f.memRunsFrom M (a, S) n x) :
    x.mapRet (atMem S) = x ∧ f.memRunsFrom M (a, T) n (x.mapRet (atMem T)) := by
  obtain ⟨p, hpEnter, e, he, rfl⟩ := (Func.memRunsFrom_run hne).1 h
  have hne' : Ev.NotStuck e := fun st hst => by subst hst; exact hne st rfl
  obtain ⟨h1, h2⟩ := Func.memCall_ignoresMemory hp (hs.places hf) hpEnter
    (fun args' vs k S'' hr => Func.memOps_returns M n f (f.bindParams args') p.1 hr)
    (fun args' e' hne'' h' =>
      Module.memOps_ignoresMemory hp hfree n s f (f.bindParams args') p.1 S.enter T.enter e'
        hf hs (Func.enter_ops hpEnter).1 (Memories.settled_enter _)
        (Memories.settled_enter _) hne'' h') hne' he
  refine ⟨by rw [← Ev.dropLeft_mapRet, h1], (Func.memRunsFrom_run hne.mapRet).2
    ⟨p, hpEnter, _, h2, (Ev.dropLeft_mapRet T e).symm⟩⟩

/-- A function of `M` that reaches no memory runs out of fuel from
some memories exactly when it does from any others, at the same budget. -/
theorem Func.memRunsFrom_exhausted_iff
    (hp : PlacesIgnoreMemory d Mem unit)
    (hfree : OpsIgnoreMemory d Mem unit)
    {s : Name} {f : Func d} (hf : M.func? s = some f) (hs : M.table.ReachesNoMemory s)
    (a : HVector toType (f.params.map (·.2))) (S T : Memories Mem unit) (n : Nat) :
    (f.memRunsFrom M (a, S) n).outcomes .fuelExhausted ↔
      (f.memRunsFrom M (a, T) n).outcomes .fuelExhausted :=
  ⟨fun h => (Func.memRunsFrom_ignoresMemory hp hfree hf hs a S T n (Ev.notStuck_ok _) h).2,
    fun h => (Func.memRunsFrom_ignoresMemory hp hfree hf hs a T S n (Ev.notStuck_ok _) h).2⟩

/-- A function of `M` that reaches no memory and whose parameter
types have finitely many argument vectors has its runs from given memories
bounded by one budget: each argument vector has its own, and the memories
do not change it. -/
theorem Func.memRunsFrom_boundedBy_of_finite
    (hp : PlacesIgnoreMemory d Mem unit)
    (hfree : OpsIgnoreMemory d Mem unit)
    {s : Name} {f : Func d} (hf : M.func? s = some f) (hs : M.table.ReachesNoMemory s)
    (hfin : ∃ L : List (HVector toType (f.params.map (·.2))), ∀ a, a ∈ L) :
    ∃ B, (f.memRunsFrom (Mem := Mem) (unit := unit) M).BoundedBy B := by
  obtain ⟨L, hL⟩ := hfin
  obtain ⟨B, hB⟩ := exists_common_bound hL
    (fun a m => (f.memRunsFrom M (a, (Memories.empty : Memories Mem unit)) m).outcomes
      .fuelExhausted)
    (fun _ _ _ hle hq => Func.memRunsFrom_exhausted_down hle hq)
  refine ⟨B, fun ⟨a, S⟩ => ?_⟩
  have hiff := Func.memRunsFrom_exhausted_iff hp hfree hf hs a S Memories.empty
  rcases hB a with h | h
  · exact .inl fun m => (hiff m).2 (h m)
  · exact .inr fun m hm hq => h m hm ((hiff m).1 hq)

end

end Koan
