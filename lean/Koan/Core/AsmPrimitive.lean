import Koan.Core.AsmNoWorld
import Koan.Core.Semantics
import Koan.Execution.MemoryObligations

/-!
# A single assembly instruction without a world

The one-instruction memory relation is the projection of all worlds, starting
from the supplied memories. A whole function instead keeps its escapes and
one keyed oracle across instructions, in `Koan.Core.AsmRuns`.
-/

namespace Koan.Core

open Memory

variable {N : Type} [DecidableEq N] {w : N → Nat} (μ : Nat → N)

/-- Re-index an admitted response at the instruction's actual result types. -/
def typedAsm (oracle : AsmOracle N) (b : AsmBlock) (ts rs : List Ty)
    (args : HVector toType ts) :
    TraceM (Act AsmRequest AsmTraceAnswer) (TraceState N w) (HVector toType rs) :=
  fun s result => match result with
    | .ok (vs, tr, after) => traceAsm μ oracle b rs args.toDVals s (.ok (vs.toDVals, tr, after))
    | .error (r, tr) => traceAsm μ oracle b rs args.toDVals s (.error (r, tr))

/-- The state-free and memory projections choose one world before computing
the response. Here the only operation starts with no earlier escapes. -/
def asmMemoryStep (b : AsmBlock) (ts rs : List Ty) (args : HVector toType ts) :
    StateT (Memories N w) SetM (HVector toType rs) := fun mem out =>
  let run := asmNoWorld (fun oracle => typedAsm μ oracle b ts rs args) (TraceState.init mem)
  match out with
  | .ub r => run (.ub r)
  | .ok (vs, after) => ∃ st, run (.ok (vs, st)) ∧ after = st.mem

end Koan.Core
