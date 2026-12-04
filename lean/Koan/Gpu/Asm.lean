import Koan.Gpu.Ops

/-! The assembly sites of a core and GPU module, retaining the instruction's
parameters and results for the operational interpreters. -/

namespace Koan.Gpu

/-- Evidence that the actual sum instruction is an assembly block. -/
inductive Assembly : CoreGpu.Op → Type where
  | block (b : Core.AsmBlock) (params results : List Core.Ty) :
      Assembly (.inl (.asmBlock b params results))

/-- The selected operation, retaining its input and result types. -/
def assembly? : (op : CoreGpu.Op) → Option (Assembly op)
  | .inl (.asmBlock b ts rs) => some (.block b ts rs)
  | _ => none

def opAssembly (op : CoreGpu.Op) := (assembly? op).isSome

end Koan.Gpu
