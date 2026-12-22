import VersoManual
import Koan.Execution.TraceChain
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on calls between two steps, which renders
`Koan.Execution.TraceChain` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Calls between two steps: readable blocks" =>

:::moduleDocs (fingerprint := "5729303880721885546")
:::

:::readable Koan.Module.callHead? Koan.Module.CallChain Koan.Module.CallChain.unique (fingerprint := "1562120382787103263")
*Definition: chains of calls.* $`\mathrm{callHead}_M(os)` is the ops of
the entry block of the function of $`M` that the first op of $`os` calls,
in its place or as a proper tail call, when that op names its callee, a
function of $`M` with an entry block. The ops
$`os` start a chain of $`c` calls when $`c` such calls follow each other
into entry blocks, before an op that is not one:

$$`\frac{\mathrm{callHead}_M(os) = \mathsf{none}}{\mathrm{chain}_M(os, 0)}
\qquad
\frac{\mathrm{callHead}_M(os) = \mathsf{some}~body \quad \mathrm{chain}_M(body, c)}{\mathrm{chain}_M(os, c + 1)}`

*Theorem.* A list of ops starts at most one chain.
:::

:::readable Koan.Module.callHead?_noCallee Koan.Module.callHead?_call Koan.Module.callHead?_picked (fingerprint := "9402671664916845276")
*Theorems.* An op with no callee starts no call. A call of a function of
the module that enters it, in its place or not, starts a call of its entry
block's ops: a proper tail call starts one too (ADR-2026-11-09-1553). An
op whose callee is picked starts no call: its rule shows a step first.
:::

:::readable Koan.Module.callHead?_noFunc (fingerprint := "10359095971491272434")
*Theorem.* Ops whose first op calls a symbol that names no function of
the module, as a call to an external declaration does, start no call: the
call runs by the external-call rule, and enters no callee.
:::

:::readable Koan.Module.exists_callBound (fingerprint := "2983814636049691069")
*Theorem: the bound.* Every module $`M` has a $`W > 0` with $`c + 2 \le W`
whenever $`\mathrm{chain}_M(os, c)`: a chain that starts with a call goes
on from the entry block of one of the finitely many functions of $`M`. The
bound leaves room for one step more than the chain: a call whose callee is
picked spends its rule's step before its callee's chain starts.
:::

:::readable Koan.Func.traceOps_silent (fingerprint := "17561617182459762858")
*Theorem: a cycle never shows a step again.* When $`os` starts no chain,
only an endless one, and what a call does at the places of a signature
shows nothing, every path of a traced run of $`os` that is not stuck
runs out of fuel and shows nothing: each call calls again in its callee,
and never returns.
:::
