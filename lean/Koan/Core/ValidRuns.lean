import Koan.Core.CallFree
import Koan.Core.IndirectCallLaws
import Koan.Execution.Calls

/-!
# Every valid core function

Two facts about the ops of a valid core module give the three obligations
of the section on fuel and progress for the runs with memory of every
function of the module, on every argument vector of its parameter types,
poison included, calls and recursion included (the section on core
functions with memory). A function may call itself, or another function
that calls it back, and branches and loops are included.

* _Every core op with no callee is total_:
  these are every core op but the call and tail-call forms, each total by the obligations of its
  family, and the ops that `Core.Op.memCases` gives their own rules
  (`docs/decisions/semantics-effects.md#soundness`) total with memory by
  those rules. `call` needs no rule of its own: its way to go on is its
  callee's run, which the induction on the budget in the section on
  progress with calls covers.
* _Every core function valid in the context of a module runs within that
  module_. Validation's rule for `call @g` asks that the module's symbol
  table give `@g` the type of the call, its operand types and its result
  types, which is what a call needs. Its rule for `tail_call @g` asks that
  the table give `@g`, a function of the module, its operand types and the
  caller's result types, which is what a tail call needs, and an indirect
  call or tail call picks only a function that its site accepts; `br`,
  `cond_br`, `ret` and `unreachable` keep to the rules of their
  terminators, as for a function without calls.

The facts for core functions without calls need only the function's own
validity, in any context. These need the validity of its whole module,
whose functions it may call.
-/

namespace Koan.Core

/-- A core op that names the function it calls is `call` or `tail_call`, of
that function. -/
theorem Op.eq_call_of_callee {op : Op} {s : Name}
    (h : callee? (d := CoreDialect) op = some (.fixed s)) :
    (∃ ts rs bv, op = .call s ts rs bv) ∨ ∃ ts, op = .tailCall s ts := by
  cases op <;> cases h <;> first | exact .inl ⟨_, _, _, rfl⟩ | exact .inr ⟨_, rfl⟩

/-- Every core op with no callee that touches no
memory and reads no item of the run is total in the set monad: every core
op but `call` and the ops that `Op.memCases` gives their own rules
(`docs/decisions/semantics-effects.md#soundness`). -/
theorem Op.total_all (op : Op)
    (h : callee? (d := CoreDialect) op = none)
    (hm : op.touchesMemory = false) (hi : op.readsItems = false) : OpTotal (d := CoreDialect) op := by
  cases hc : op.isCall with
  | false => exact op.total hc hm hi
  | true =>
    cases op <;> try cases hc
    all_goals cases h

/-- Every function of a valid core module runs within the module: each
`call` names a definition or declaration accepting its signature, by its validation rule,
and its terminators keep to their rules. -/
theorem inModule_of_valid {M : Module CoreDialect} {f : Func CoreDialect}
    (hv : f.Valid M.context) : f.InModule M where
  calls b hb o ho hT s h := by
    obtain ⟨ts, rs, bv, hop⟩ | ⟨ts, hop⟩ := Op.eq_call_of_callee h
    case inr => rw [hop] at hT; cases hT
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
    have hvalid : validOp ⟨M.context.symbols, f.results, M.context.layouts, M.context.globals, M.context.declarations, M.context.target⟩ b.body[i].op :=
      (hv.ops b hb i b.body[i] (List.getElem?_eq_getElem hi)).2.2.2.2.2.2.2.2.2.1
    rw [hop] at hvalid ⊢
    rcases hvalid with ⟨-, h⟩ | h
    · exact (M.callable_iff_valid s ts rs).2 (.inl h)
    · exact (M.callable_iff_valid s ts rs).2 (.inr (SymbolTable.declarations_of_and (t := M.table)
        (q := fun ps _ _ => sitesAllowed M.context.layouts ps.length ts bv) h))
  picks _ _ o _ _ hc args s picked := setPicked_callable o.op hc _ args s picked
  tails b hb o ho hT s h := by
    obtain ⟨ts, rs, bv, hop⟩ | ⟨ts, hop⟩ := Op.eq_call_of_callee h
    · rw [hop] at hT; cases hT
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
    have hvalid : validOp ⟨M.context.symbols, f.results, M.context.layouts, M.context.globals, M.context.declarations, M.context.target⟩ b.body[i].op :=
      (hv.ops b hb i b.body[i] (List.getElem?_eq_getElem hi)).2.2.2.2.2.2.2.2.2.1
    rw [hop] at hvalid ⊢
    exact Module.tailTyped_of_symbols hvalid
  tailPicks _ _ o _ _ hc args s picked := setPicked_callable o.op hc _ args s picked
  jumps _ _ o _ hT args _ h := Op.exit_goto o.op args hT h
  returns b hb o ho _ args h := by
    obtain ⟨ts, hts⟩ := Op.exit_ret o.op args h
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
    have hvalid : validOp ⟨M.context.symbols, f.results, M.context.layouts, M.context.globals, M.context.declarations, M.context.target⟩ b.body[i].op :=
      (hv.ops b hb i b.body[i] (List.getElem?_eq_getElem hi)).2.2.2.2.2.2.2.2.2.1
    rw [hts] at hvalid ⊢
    exact hvalid

end Koan.Core
