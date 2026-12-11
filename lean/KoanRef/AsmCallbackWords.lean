import KoanRef.RunWorld

/-!
# The words of a world with callbacks and assembly

One ordered word answers each visible act of a run with callbacks and
assembly: an answer or a callback request, spelled as the callback world
spells it (`CallbackCalls.Raw`), or `ub "REASON"`, the fault that only an
observable assembly block that declares `may_ub` accepts. The callback
reader reads the first kind at a call, a callback and a volatile access.
The assembly reader reads an answer as a block's returned response and a
fault as its declared fault; a callback request answers no block.
-/

namespace KoanRef.AsmCallbackCalls

open Koan

variable [Gpu.WorkItem]

/-- One ordered word of a world with callbacks and assembly. -/
inductive Word where
  | response (raw : CallbackCalls.Raw)
  | fault (reason : String)

/-- The callback reader of these words: a response reads as the callback
world reads it, and a fault answers no call, callback or volatile access. -/
def reader : CallbackWorld.Reader CoreGpu Word where
  target
    | .response raw => raw.target
    | .fault _ => none
  values ts
    | .response raw => CallbackCalls.reader.values ts raw
    | .fault _ => .error "a ub line answers only assembly"

/-- The assembly reader of these words at a block's result types: an answer
returns, a fault is the block's fault, and a callback request is refused. -/
def readAsm : Gpu.ReadAsm Word
  | ts, .response raw => match raw.target with
    | none => .returned <$> typedAnswer ts raw.body
    | some name => .error s!"a callback to @{name} answers no assembly"
  | _, .fault reason => .ok (.ub reason)

end KoanRef.AsmCallbackCalls
