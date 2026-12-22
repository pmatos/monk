import VersoManual
import Koan.Execution.TraceEntersAllowed
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on an entry allowed by an entry, which renders
`Koan.Execution.TraceEntersAllowed` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "An entry allowed by an entry: readable blocks" =>

:::moduleDocs (fingerprint := "10208449416825466613")
:::

:::readable Koan.Func.TEnters.allowed Koan.Func.TTailEnters.allowed (pin := Koan.HooksTraceMonotone) (fingerprint := "16312004503846140113")
*Theorems: an entry allowed by an entry.* When what a call does at the
places of a signature is monotone in the traced layer, a call's entry on
arguments and from a traced state that refine others is allowed by its
entry on those others: by UB of the call, at every budget and on every
entry block, after acts that the entry's first refine; or by an entry whose
acts, traced state and callee's environment the entry's refine. So for a
tail call's entry.
:::
