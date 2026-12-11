import VersoManual
import Koan.Execution.Frame
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the frame effect, which renders
`Koan.Execution.Frame` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "The frame effect: readable blocks" =>

:::moduleDocs (fingerprint := "15400666483781047858")
:::

:::readable Koan.MonadFrame (fingerprint := "14366358767069057035")
*Definition: the frame effect.* A way of computing has the frame effect
when it can run a computation $`x` as the run of one call,
$`\mathrm{frame}(x)`: it enters a frame before $`x` and leaves it after.
The interpreter runs every function in a frame of its own, so that a
call's stack allocations are freed when it returns (ADR-2026-11-09-1548).

It can also run $`x` as a proper tail call, $`\mathrm{tail}(x)`: it
leaves the current call's frame before $`x` and enters a frame for the
callee, which keeps it when $`x` returns; the enclosing $`\mathrm{frame}`
of the call that began the chain of tail calls then leaves it (#260). So
the callee runs at its caller's depth, and a chain of tail calls keeps the
depth of its first caller (ADR-2026-11-09-1553).
:::

:::readable Koan.inFrame Koan.inFrame_setM (pin := Koan.instMonadFrameSetM) (fingerprint := "16621919861912063984")
*Definition: a frame of the interpreter.* The interpreter's computations
may also end stuck. Running one in a frame runs, in a frame of the way of
computing, the computation of the ways it may end, stuck ones included.

*Theorem: the set monad has no memory.* In the set monad a frame is the
computation itself: $`\mathrm{frame}(x) = x`. So the runs of the set
monad are those of M0.
:::

:::readable Koan.inTail Koan.inTail_setM (fingerprint := "1892483335343400690")
*Definition: a tail call of the interpreter.* Running one of the
interpreter's computations as a tail call runs, as a tail call of the way
of computing, the computation of the ways it may end, stuck ones
included.

*Theorem: the set monad has no memory.* In the set monad a tail call is
the computation itself: $`\mathrm{tail}(x) = x`.
:::
