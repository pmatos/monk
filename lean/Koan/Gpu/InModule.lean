import Koan.Gpu.AsmQuietRuns
import Koan.Gpu.WorkGroup
import Koan.Sum.RunLaws
import Koan.Core.MemoryCallRefine
import Koan.Validation.Nest
import Koan.Sum.TextLaws

/-!
# A valid function of the core and `gpu` runs within its module

Validation's rule for a core op in the sum `CoreGpu` is the core's rule
over the symbols whose types are all the core's. So a valid `call` names a
definition or declaration accepting its signature, a valid `tail_call` a
function of the module that takes its operands and gives the caller's
result types (#54), and a successful indirect pick a function of that
module that the run can call or tail-call. The core's terminators keep to
their rules, and an op of `gpu` is no terminator and calls no function. With
memory, the exit of each terminator is tied to the set monad, wherever a run
names the sum's memories. `Koan.Gpu.Runs` builds the sum's guarantees on
these two theorems.
-/

namespace Koan.Gpu

variable [WorkItem]

/-- A valid function of the sum runs within its module: a `call` names a
function of the module of its type, and the core's terminators keep to
their rules. -/
theorem inModule_of_valid {M : Module CoreGpu} {f : Func CoreGpu} (hv : f.Valid M.context) :
    f.InModule M where
  calls b hb o ho hT s h := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
    have hvalid : validOp ⟨M.context.symbols, f.results, M.context.layouts, M.context.globals, M.context.declarations, M.context.target⟩ b.body[i].op :=
      (hv.ops b hb i b.body[i] (List.getElem?_eq_getElem hi)).2.2.2.2.2.2.2.2.2.1
    generalize b.body[i].op = op at hT h hvalid ⊢
    rcases op with op | op
    · obtain ⟨ts, rs, bv, rfl⟩ | ⟨ts, rfl⟩ := Core.Op.eq_call_of_callee h
      case inr => cases hT
      change Dialect.sum.BaseValidOp _ _ at hvalid
      unfold Dialect.sum.BaseValidOp Dialect.sum.baseContext at hvalid
      split at hvalid
      · rename_i c hc
        obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hc
        apply (M.callable_iff_valid s (ts.map .inl) (rs.map .inl)).2
        rcases hvalid with ⟨-, hvalid⟩ | hdecl
        · left
          obtain ⟨t, ht, hb⟩ := Option.bind_eq_some_iff.mp hvalid
          obtain ⟨ps, hps, hb⟩ := Option.bind_eq_some_iff.mp hb
          obtain ⟨rs', hrs, hb⟩ := Option.bind_eq_some_iff.mp hb
          cases hb
          change M.symbols s = some t at ht
          rw [ht]
          obtain ⟨tp, tr⟩ := t
          change tp.mapM _ = _ at hps
          change tr.mapM _ = _ at hrs
          rw [Dialect.sum.eq_map_of_mapM_getLeft hps, Dialect.sum.eq_map_of_mapM_getLeft hrs]
          rfl
        · right
          dsimp only [OpContext.declarations, Module.context, ModuleContext.declarations] at hdecl
          unfold SymbolTable.declarations at hdecl ⊢
          simp only [Bool.and_eq_true, List.any_eq_true] at hdecl ⊢
          obtain ⟨hnone, e, he, hname, hcall⟩ := hdecl
          refine ⟨hnone, e, he, hname, ?_⟩
          split at hcall
          · rename_i ps qs hp hq
            rw [Dialect.sum.eq_map_of_mapM_getLeft hp, Dialect.sum.eq_map_of_mapM_getLeft hq]
            exact acceptsCall_map (a := CoreDialect) (b := CoreGpu) Sum.inl
              (by first | exact ((Bool.and_eq_true _ _).mp hcall).1 | exact hcall.1)
          · contradiction
      · exact hvalid.elim
    · cases op <;> cases h
  jumps _ _ o _ hT args i h := by
    generalize o.op = op at hT args h ⊢
    rcases op with op | op
    · obtain ⟨hlt, hr⟩ := Core.Op.exit_goto op _ hT h
      exact ⟨hlt, by change (returnTypes op).map _ = []; rw [hr]; rfl⟩
    · cases op <;> cases hT
  returns b hb o ho hT args h := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
    have hvalid : validOp ⟨M.context.symbols, f.results, M.context.layouts, M.context.globals, M.context.declarations, M.context.target⟩ b.body[i].op :=
      (hv.ops b hb i b.body[i] (List.getElem?_eq_getElem hi)).2.2.2.2.2.2.2.2.2.1
    generalize b.body[i].op = op at hT args h hvalid ⊢
    rcases op with op | op
    · obtain ⟨ts, rfl⟩ := Core.Op.exit_ret op _ h
      change Dialect.sum.BaseValidOp _ _ at hvalid
      unfold Dialect.sum.BaseValidOp Dialect.sum.baseContext at hvalid
      split at hvalid
      · rename_i c hc
        obtain ⟨rs, hrs, rfl⟩ := Option.map_eq_some_iff.mp hc
        change ts = rs at hvalid
        subst hvalid
        exact (Dialect.sum.eq_map_of_mapM_getLeft hrs).symm
      · exact hvalid.elim
    · cases op <;> cases hT
  picks _ _ o _ _ hc args s picked := by
    generalize o.op = op at hc args picked ⊢
    cases op with
    | inl op => exact Core.setPicked_callable op hc _ (HVector.ofSum args) s picked
    | inr op => cases op <;> cases hc
  tails b hb o ho hT s h := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
    have hvalid : validOp ⟨M.context.symbols, f.results, M.context.layouts, M.context.globals, M.context.declarations, M.context.target⟩ b.body[i].op :=
      (hv.ops b hb i b.body[i] (List.getElem?_eq_getElem hi)).2.2.2.2.2.2.2.2.2.1
    generalize b.body[i].op = op at hT h hvalid ⊢
    rcases op with op | op
    · obtain ⟨ts, rs, bv, rfl⟩ | ⟨ts, rfl⟩ := Core.Op.eq_call_of_callee h
      case inl => cases hT
      change Dialect.sum.BaseValidOp _ _ at hvalid
      unfold Dialect.sum.BaseValidOp Dialect.sum.baseContext at hvalid
      split at hvalid
      · rename_i c hc
        obtain ⟨rs, hrs, rfl⟩ := Option.map_eq_some_iff.mp hc
        obtain ⟨t, ht, hb⟩ := Option.bind_eq_some_iff.mp hvalid
        obtain ⟨ps, hps, hb⟩ := Option.bind_eq_some_iff.mp hb
        obtain ⟨rs', hrs', hb⟩ := Option.bind_eq_some_iff.mp hb
        cases hb
        change M.symbols s = some t at ht
        apply Module.tailTyped_of_symbols
        rw [ht]
        obtain ⟨tp, tr⟩ := t
        change tp.mapM _ = _ at hps
        change tr.mapM _ = _ at hrs'
        change f.results.mapM _ = _ at hrs
        rw [Dialect.sum.eq_map_of_mapM_getLeft hps, Dialect.sum.eq_map_of_mapM_getLeft hrs',
          Dialect.sum.eq_map_of_mapM_getLeft hrs]
        rfl
      · exact hvalid.elim
    · cases op <;> cases h
  tailPicks _ _ o _ _ hc args s picked := by
    generalize o.op = op at hc args picked ⊢
    cases op with
    | inl op => exact Core.setPicked_callable op hc _ (HVector.ofSum args) s picked
    | inr op => cases op <;> cases hc

variable {N : Type} [DecidableEq N] (lay : N → MemLayout) (ρ : DialectEffects.Mem CoreGpu → N) (L :
    RunItems)

/-- A valid function of the sum runs within its module with memory, wherever
a run names the sum's memories: each of its terminators is the core's, and
its exit is tied. -/
theorem inModuleAt_of_valid {M : Module CoreGpu} {f : Func CoreGpu} (hv : f.Valid M.context) :
    f.InModuleAt lay ρ L M :=
  (inModule_of_valid hv).inModuleAt_of_tied lay ρ L (fun _ _ o _ hT => by
    rcases ho : o.op with op | op
    · exact Dialect.sum.opExitLiftsSetM_inl (Core.Op.exitLiftsSetM op)
    · rw [ho] at hT; cases op <;> cases hT)
    (fun _ _ o _ _ hc args S s S' picked => by
      generalize o.op = op at hc args picked ⊢
      cases op with
      | inl op =>
        exact Core.picked_callable lay (ρ ∘ Sum.inl) L op hc _ (HVector.ofSum args) S s S' picked
      | inr op => cases op <;> cases hc)
    fun _ _ o _ _ hc args S s S' picked => by
      generalize o.op = op at hc args picked ⊢
      cases op with
      | inl op =>
        exact Core.picked_callable lay (ρ ∘ Sum.inl) L op hc _ (HVector.ofSum args) S s S' picked
      | inr op => cases op <;> cases hc

end Koan.Gpu
