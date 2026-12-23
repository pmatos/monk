import VersoManual
import Koan.Execution.ExternalCallPaths
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "A marked external call, one place at a time" =>

:::moduleDocs (fingerprint := "6011097834275083322")
:::

:::readable Koan.ExtRule Koan.Func.ExtCallPath Koan.Func.extCallAwait_iff (fingerprint := "17871248710449533975")
*Definition: the ways a marked external call ends.* `ExtRule` is the shape of the world's rule that runs a declaration. Every path of a call of a marked declaration is one of these. A result's slot hits UB. An argument hits UB as the frame is entered. The world's exchange ends without returning. The world answers with values of the wrong types. The values that leave the slots hit UB. Or the call returns the values that leave the slots, with the frame left. This holds whatever runs the world's rule, just as for a call of a function of the module.
:::

:::readable Koan.CallInteraction.interactCall_ret_ticks (fingerprint := "14157262223163336958")
Suppose the places of a call show no step. Then an interactive external call that returns has the same fuel left, and shows as many steps, as some return of the world's rule. That return is on some arguments and result types and from some traced state. A marked declaration's slots, copies and results show no step.
:::
