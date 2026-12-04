import VersoManual
import Koan.Execution.TraceCallSource
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on a traced call of the target, followed back, which renders
`Koan.Execution.TraceCallSource` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "A traced call of the target, followed back: readable blocks" =>

:::moduleDocs (fingerprint := "11913205412904958207")
:::

:::readable Koan.Func.TCallsAt.source Koan.Func.TCallsAt.extMonotone (pin := Koan.Func.TCallsAt) (pin := Koan.OpTracePickMonotone) (fingerprint := "4804680660873803862")
*Theorems: a traced call of the target is one of the source.* Let the
operands $`\vec{v}` refine $`\vec{v}'`, the traced state $`s` refine
$`s'`, the module $`M'` call each symbol that $`M` can call, and the rule
of the op be monotone in the traced layer when its callee is picked. A
call of the op in $`M'` on $`\vec{v}'` from $`s'` to a symbol, after the
acts $`t_0'`, is a call in $`M` on $`\vec{v}` from $`s` to the same symbol
with the same steps, on arguments that the target's refine, after acts
that the target's refine one by one, from a traced state that the
target's refines; or the source's rule is UB after acts that the target's
first show, refined. When the
external-call rule is monotone, under an agreement of external calls, at
the symbol and types of each op that names its callee, and at every symbol
for the types of each op that picks it, it is monotone under that
agreement at the symbol and types of every call of the op.
:::
