import Koan.Core.Rejects
import Koan.Validation.CheckModule

/-!
The validation check needs a dialect's types to be comparable for equality,
and its two rules to be decidable. The core dialect's types can be
compared, the rule of its types is decided where it is stated, and the
rule of its ops is decided below, case by case. With them, the check
covers every core op: the general rules check each op's
operand and result types, its place in its block, its successors and its
uses against its signature, and the core rules add the rules of `ret`,
`call`, `zext`, `sext`, `trunc`, `fpext`, `fptrunc`, `sitofp`, `uitofp`,
`alloca`, the loads and stores of an integer, a pointer or a float,
`fieldAddr`, `globalAddr` and `funcAddr`, the target of `asmBlock`, and
those of the float ops'
reserved words and rounding modes.
-/

namespace Koan.Core

instance (ctx : OpContext CoreDialect) : DecidablePred (Op.Valid ctx) := fun o => by
  cases o <;> unfold Op.Valid <;> infer_instance

end Koan.Core

namespace Koan

instance : DecidableDialectValidation CoreDialect where
  decValidTy t := inferInstanceAs (Decidable (Core.Ty.Valid t))
  decValidOp ctx o := inferInstanceAs (Decidable (Core.Op.Valid ctx o))
  decValidFunc _ _ _ := inferInstanceAs (Decidable (Core.Func.TailValid _ _ _))
  decValidSigAttrs L p t as :=
    inferInstanceAs (Decidable (Core.Ty.sigAttrsAllowed L p t as = true))

end Koan

/-!
# The rejected function, checked

The check finds a problem in the function `@f` of the section on a rejected
function, in any module, since it decides validation and validation
rejects that function. Its one problem names the block that the entry does
not reach, `^dead`.
-/

namespace Koan.Core.Rejects

/-- The check finds a problem in `deadBlock`, in any module. -/
theorem deadBlock_problems {lk : Lookup CoreDialect} {ctx : ModuleContext CoreDialect}
    (h : lk.Agrees ctx) : deadBlock.problems lk ≠ [] :=
  fun e => deadBlock_rejected ctx ((Func.problems_eq_nil h).mp e)

/-- `deadBlock` alone in a module whose location table has `@0`. -/
def deadModule : Module CoreDialect := ⟨[], [], [.func deadBlock], [(0, .unknown)], none⟩

#guard deadModule.problems ==
  [{ message := "block ^dead is not reachable from the entry", func := some "f",
     block := some "dead", loc := some 0 }]

end Koan.Core.Rejects
