import Koan.Execution.MemoryCallPlaces
import Koan.Execution.MemoryTotal

/-!
# Progress and no stuck path, with memory

A run with memory of a function is never stuck, and has an outcome at every
budget, when every function of its module is valid and runs within the
module with memory, calls and recursion included, whatever its ops do to
the memories.

The proof is the proof for runs in the set monad (the section on progress
with calls), read from given memories (the section on how a run with memory
ends), and stands beside it
(`docs/decisions/semantics-interpreter.md#memory-and-progress-with-memory`). It is by induction on
the budget, for every function of the module at once, from any op of any
of its blocks on, and from any memories. Its invariant is the one of the
section on jumps: before an op, the environment holds every value in scope
at the op. Each step goes on from the memories that the step before it
ended with, and the claim holds from every memories, so it covers the rest
of the run from those. A call runs its callee from the memories with a new
frame entered, which the induction covers, and leaves the frame on each
path that returns, from which the caller goes on. A tail call runs its
callee from the memories with the caller's frame left and a fresh one
entered, on what the places of its parameters give it there, which the
induction covers too, and its callee's returns end the caller's run. `Koan.Execution.MemoryHasPath` gives progress.

Showing that no path is stuck needs nothing of the ops' semantics: an op
that may end in many ways, from any memories, is never stuck in any of
them. Progress needs each op that runs by its own rule, and the rule of each
op whose callee is picked (#48), to have an outcome from the memories it
starts from, which a dialect lawful in its totality gives at every naming.
-/

namespace Koan

open SetM Memory

/-! # Runs of ops with memory -/

section

variable {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem]
  {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d (StateT (Memories Mem unit) SetM)]
  [DialectValidation d] {ctx : ModuleContext d} {M : Module d}

/-- A tail call of a function that `M` can tail-call, with `n` steps for
the callee, from any memories, has no stuck path, when no run with memory of a
function of `M` with at most `n` steps, from the entry of its body,
is stuck from any memories. -/
theorem Module.memTail_noStuck (hv : ∀ g ∈ M.funcs, g.Valid ctx) {N : Nat}
    (ih : ∀ m < N + 1, ∀ f ∈ M.funcs, ∀ b ∈ f.blocks, ∀ (i : Nat) (env : Env d),
      i < b.body.length → env.Scoped f b.label i → ∀ S : Memories Mem unit,
        NoStuck (fromState (Func.runOps (m := StateT (Memories Mem unit) SetM) M m f env
          (b.body.drop i)) S))
    {ts rs : List d.Ty} {s : Name} (hok : M.tailTyped ts rs s = true)
    {us : List d.Ty} (args : HVector toType us) (hty : args.toDVals.map (·.1) = ts) {n : Nat}
    (hn : n ≤ N) (S : Memories Mem unit) :
    NoStuck (fromState (match M.func? s with
      | some g =>
        if g.results = rs then do
          let (body, _) ← liftExcept (g.enter args.toDVals)
          Func.tailBody (fun g env os => Func.runOps M n g env os) g args.toDVals body
        else liftExcept (stuck s!"@{s} returns values of types other than its caller's result types")
      | none => liftExcept (stuck s!"@{s} is not a function of the module, which a tail call needs") :
        ExceptT Stuck (StateT (Memories Mem unit) SetM) (Result (List (DVal d) × Nat))) S) := by
  unfold Module.tailTyped at hok
  split at hok
  · rename_i g hg
    try simp only [hg]
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨hgp, hgr⟩ := hok
    rw [ite_eq_left hgr]
    have hgm : g ∈ M.funcs := List.mem_of_find?_eq_some hg
    have hvg := hv g hgm
    obtain ⟨e, he, hep⟩ := hvg.entry
    have hem : e ∈ g.blocks := List.mem_of_mem_head? he
    have hty' : args.toDVals.map (·.1) = g.params.map (·.2) := hty.trans hgp.symm
    simp only [Func.enter_ok he hep hty', liftExcept_ok_bind]
    exact NoStuck.fromState_tailBody (fun args' S ha => by
      have h := ih n (by omega) g hgm e hem 0 _ (List.length_pos_iff.2 (hvg.blocksNonEmpty e hem))
        (Env.scoped_params hvg he hep (ha.trans hty')) S
      rwa [List.drop_zero] at h) S
  · cases hok
/-- No path of a run with memory of a function of the module `M` is stuck,
from any op of any of its blocks on, with an environment that holds the
values in scope there, from any memories, when every function of `M` is
valid and runs within `M` with memory. -/
theorem Module.calls_memNoStuck (hv : ∀ g ∈ M.funcs, g.Valid ctx)
    (hm : ∀ g ∈ M.funcs, g.MemInModule unit M) (n : Nat) :
    ∀ f ∈ M.funcs, ∀ b ∈ f.blocks, ∀ (i : Nat) (env : Env d), i < b.body.length →
      env.Scoped f b.label i → ∀ S : Memories Mem unit,
        NoStuck (fromState (Func.runOps (m := StateT (Memories Mem unit) SetM) M n f env
          (b.body.drop i)) S) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro f hf b hb i env hi hold S
    cases n with
    | zero => simp only [Func.runOps, fromState_pure]; exact NoStuck.pure'
    | succ n =>
    have hvf := hv f hf
    have ho := List.getElem_mem hi
    obtain ⟨hreg, ⟨args, hargs⟩, hrty, hlast, hnext⟩ := Func.op_ready_of_scoped hvf hb hi hold
    rw [List.drop_eq_getElem_cons hi]
    simp only [Func.runOps]
    rw [ite_eq_right (by simp [hreg]), hargs, liftExcept_ok_bind]
    split
    · rename_i hT
      rw [ite_eq_right (by simp [hlast hT])]
      split
      · refine NoStuck.fromState_bind (NoStuck.fromState_lift _ _) fun x S' hx => ?_
        have hex := fromState_lift_ok hx
        cases x with
        | ret =>
          rw [ite_eq_left ((hm f hf).returns b hb _ ho hT args _ _ hex), fromState_pure]
          exact NoStuck.pure'
        | goto k =>
          obtain ⟨hk, hres⟩ := (hm f hf).jumps b hb _ ho hT args _ k _ hex
          obtain ⟨tgt, env', hj, htm, hold'⟩ := Func.jump_ok hvf hb hi hold hT hres hk
          dsimp only
          rw [hj, liftExcept_ok_bind]
          have hns := ih n (by omega) f hf tgt htm 0 env'
            (List.length_pos_iff.2 (hvf.blocksNonEmpty tgt htm)) hold' S'
          rwa [List.drop_zero] at hns
      · rename_i s heq
        exact Module.memTail_noStuck hv ih ((hm f hf).tails b hb _ ho hT s heq) args
          (HVector.toDVals_types args) (Nat.le_refl n) S
      · rename_i heq
        refine NoStuck.fromState_bind (NoStuck.fromState_lift _ _) fun s S₁ hs => ?_
        cases n with
        | zero => rw [fromState_pure]; exact NoStuck.pure'
        | succ n =>
        exact Module.memTail_noStuck hv ih
          (Module.tailTyped_of_tailCallable ((hm f hf).tailPicks b hb _ ho hT heq args S s S₁ (fromState_lift_ok hs))) args.tail
          (HVector.toDVals_types _) (Nat.le_succ n) S₁
    · rename_i hT
      have hTf : isTerminator b.body[i].op = false := by simpa using hT
      split
      · refine NoStuck.fromState_bind (NoStuck.fromState_lift _ _) fun rs S' _ => ?_
        have hlen : (b.body[i].results.map (·.1)).length = rs.toDVals.length := by
          have h1 := congrArg List.length (HVector.toDVals_types rs)
          have h2 := congrArg List.length hrty
          simp only [List.length_map] at h1 h2 ⊢
          omega
        rw [Env.bind_ok _ _ hlen, liftExcept_ok_bind]
        exact ih n (by omega) f hf b hb (i + 1) _ (hnext hTf)
          (Func.scoped_next hvf hb hi hold rs hrty) S'
      · rename_i s heq
        have hok := (hm f hf).calls b hb _ ho hTf s heq
        unfold Module.callable at hok
        split at hok
        · rename_i g hg
          try simp only [hg]
          simp only [Bool.and_eq_true, beq_iff_eq] at hok
          obtain ⟨hgp, hgr⟩ := hok
          have hgm : g ∈ M.funcs := List.mem_of_find?_eq_some hg
          have hvg := hv g hgm
          obtain ⟨e, he, hep⟩ := hvg.entry
          have hem : e ∈ g.blocks := List.mem_of_mem_head? he
          have hty : args.toDVals.map (·.1) = g.params.map (·.2) :=
            (HVector.toDVals_types args).trans hgp.symm
          simp only [Func.callWith_ok (Func.enter_ok he hep hty)]
          have hns : ∀ (args' : List (DVal d)) (S : Memories Mem unit),
              args'.map (·.1) = args.toDVals.map (·.1) →
              NoStuck (fromState (Func.runOps (m := StateT (Memories Mem unit) SetM) M n g
                (g.bindParams args') e.body) S) := fun args' S ha => by
            have := ih n (by omega) g hgm e hem 0 _
              (List.length_pos_iff.2 (hvg.blocksNonEmpty e hem))
              (Env.scoped_params hvg he hep (ha.trans hty)) S
            simpa only [List.drop_zero] using this
          refine NoStuck.fromState_bind (NoStuck.fromState_callBody hns _) fun r S' hr => ?_
          match r, hr with
          | .fuelExhausted, _ => rw [fromState_pure]; exact NoStuck.pure'
          | .ret (vs, k), hr =>
            have hvs : vs.map (·.1) = returnTypes b.body[i].op :=
              ((MemReturnsTypes.callBody fun _ => Func.runOps_memReturns M n g _ _)
                S vs k S' hr).trans hgr
            have hlen : (b.body[i].results.map (·.1)).length = vs.length := by
              have h1 := congrArg List.length hvs
              have h2 := congrArg List.length hrty
              simp only [List.length_map] at h1 h2 ⊢
              omega
            simp only [hvs, ite_true, Env.bind_ok _ _ hlen, liftExcept_ok_bind]
            exact ih (min k n) (Nat.lt_succ_of_le (Nat.min_le_right _ _)) f hf b hb (i + 1) _
              (hnext hTf) (Func.scoped_results hvf hb hi hold (hvs.trans hrty.symm)) S'
        · rename_i hg
          try simp only [hg]
          simp only [hok, ↓reduceIte]
          refine NoStuck.fromState_bind (NoStuck.fromState_lift _ _) fun _ _ hvs => ?_
          cases (extCall_stateT_setM _ _ _ _ _).1 (fromState_lift_ok hvs)
      · rename_i heq
        refine NoStuck.fromState_bind (NoStuck.fromState_lift _ _) fun s S₁ hs => ?_
        cases n with
        | zero => rw [fromState_pure]; exact NoStuck.pure'
        | succ n =>
        dsimp only
        have hok := (hm f hf).picks b hb _ ho hTf heq args S s S₁ (fromState_lift_ok hs)
        unfold Module.callable at hok
        split at hok
        · rename_i g hg
          try simp only [hg]
          simp only [Bool.and_eq_true, beq_iff_eq] at hok
          obtain ⟨hgp, hgr⟩ := hok
          have hgm : g ∈ M.funcs := List.mem_of_find?_eq_some hg
          have hvg := hv g hgm
          obtain ⟨e, he, hep⟩ := hvg.entry
          have hem : e ∈ g.blocks := List.mem_of_mem_head? he
          have hty : args.tail.toDVals.map (·.1) = g.params.map (·.2) := by
            rw [HVector.toDVals_types]; exact hgp.symm
          simp only [Func.callWith_ok (Func.enter_ok he hep hty)]
          have hns : ∀ (args' : List (DVal d)) (S : Memories Mem unit),
              args'.map (·.1) = args.tail.toDVals.map (·.1) →
              NoStuck (fromState (Func.runOps (m := StateT (Memories Mem unit) SetM) M n g
                (g.bindParams args') e.body) S) := fun args' S ha => by
            have := ih n (by omega) g hgm e hem 0 _
              (List.length_pos_iff.2 (hvg.blocksNonEmpty e hem))
              (Env.scoped_params hvg he hep (ha.trans hty)) S
            simpa only [List.drop_zero] using this
          refine NoStuck.fromState_bind (NoStuck.fromState_callBody hns _) fun r S' hr => ?_
          match r, hr with
          | .fuelExhausted, _ => rw [fromState_pure]; exact NoStuck.pure'
          | .ret (vs, k), hr =>
            have hvs : vs.map (·.1) = returnTypes b.body[i].op :=
              ((MemReturnsTypes.callBody fun _ => Func.runOps_memReturns M n g _ _)
                S₁ vs k S' hr).trans hgr
            have hlen : (b.body[i].results.map (·.1)).length = vs.length := by
              have h1 := congrArg List.length hvs
              have h2 := congrArg List.length hrty
              simp only [List.length_map] at h1 h2 ⊢
              omega
            simp only [hvs, ite_true, Env.bind_ok _ _ hlen, liftExcept_ok_bind]
            exact ih (min k n) (by omega) f hf b hb (i + 1) _
              (hnext hTf) (Func.scoped_results hvf hb hi hold (hvs.trans hrty.symm)) S'
        · rename_i hg
          try simp only [hg]
          simp only [hok, ↓reduceIte]
          refine NoStuck.fromState_bind (NoStuck.fromState_lift _ _) fun _ _ hvs => ?_
          cases (extCall_stateT_setM _ _ _ _ _).1 (fromState_lift_ok hvs)

end

end Koan
