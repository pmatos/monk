import VersoManual
import Koan.Execution.CallBodyAllowed
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on a call's body allows another, whatever runs its ops, which renders
`Koan.Execution.CallBodyAllowed` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "A call's body allows another, whatever runs its ops: readable blocks" =>

:::moduleDocs (fingerprint := "11219646378548409077")
:::

:::readable Koan.TAllowed.mono Koan.TAllowedExit.mono (fingerprint := "18319730858492250418")
*Theorems: more paths allow more.* A path that a run allows is allowed by
a run with every path of the first, whether traced states are compared as
they are or once the innermost frame is left.
:::

:::readable Koan.Func.callBody_tAllowed Koan.Func.tailBody_tAllowed (fingerprint := "10237256928702904381")
*Theorems: a call's body allows another.* When what a call does at the
places of a signature is monotone, and what it gives as results is so once
the frame is left, a call's body on arguments and from a traced state that
refine others allows the other's paths, once the frame is left, when its
callee's ops, from each of its entries, allow the other's from each entry
that refines it. The ops may run by any rule, such as a run with callbacks.
So for a tail call's body, its traced states compared once the innermost
frame is left.
:::

:::readable Koan.Func.TEnters.allowedBody Koan.Func.TTailEnters.allowedBody (fingerprint := "18062732451360713106")
*Theorems: an entry allowed by an entry, whatever runs the ops.* When what
a call does at the places of a signature is monotone, a call's entry on
arguments and from a traced state that refine others is allowed by its
entry on those others: by UB of the call's body, whatever runs its ops and
on every entry block, after acts that the other entry's first refine; or by
an entry whose acts, traced state and callee's environment the other's
refine. So for a tail call's entry.
:::
