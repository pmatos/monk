import Koan.Core.AsmBlock
import Koan.Core.Observe
import Koan.Execution.TraceSeen

/-!
# The public assembly request

Observable assembly exposes the instruction, typed operands and results, and
the contents of each allocation in its declared read set that the block can
reach. Read allocations are labelled by their external handles.
-/

namespace Koan.Core

open Memory

/-- The public request of observable assembly. Only the handles whose memory it
may read appear in the visible snapshot. Results are part of the assembly signature. -/
structure AsmRequest where
  block : AsmBlock
  results : List Ty
  args : List (DVal CoreDialect)
  handles : List Nat
  seen : List (List WUnit)

/-- The target sends the same instruction and identifies the same read handles.
Its operand values and the contents shown at those handles may refine the source's. -/
def AsmRequest.IsRefinedBy (a b : AsmRequest) : Prop :=
  a.block = b.block ∧ a.results = b.results ∧ a.handles = b.handles ∧
    a.args ⊑ b.args ∧ a.seen ⊑ b.seen

theorem AsmRequest.isRefinedBy_refl (a : AsmRequest) : a.IsRefinedBy a :=
  ⟨rfl, rfl, rfl, List.isRefinedBy_refl
    (fun (v : DVal CoreDialect) => (⟨rfl, Ty.isRefinedBy_refl v.2⟩ : v ⊑ v)) _,
    List.isRefinedBy_refl (List.isRefinedBy_refl WUnit.isRefinedBy_refl) _⟩

theorem AsmRequest.isRefinedBy_trans {a b c : AsmRequest} (h : a.IsRefinedBy b)
    (k : b.IsRefinedBy c) : a.IsRefinedBy c :=
  ⟨h.1.trans k.1, h.2.1.trans k.2.1, h.2.2.1.trans k.2.2.1,
    List.isRefinedBy_trans (DVal.isRefinedBy_trans (d := CoreDialect) Ty.isRefinedBy_trans)
      h.2.2.2.1 k.2.2.2.1,
    List.isRefinedBy_trans (List.isRefinedBy_trans WUnit.isRefinedBy_trans) h.2.2.2.2 k.2.2.2.2⟩

end Koan.Core
