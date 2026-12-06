import VersoManual
import Koan.Core.AsmConsume
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Consuming an assembly response" =>

:::moduleDocs (fingerprint := "3198909397479788144")
:::

:::readable Koan.Core.finishScriptAsm Koan.Core.consumeAsm (fingerprint := "2935512469020832503")
A successful ordered lookup and a declared fault each consume one script row and append the actual event. A keyed lookup sees the same table throughout the run. Missing or inadmissible responses produce a script error.
:::

:::readable Koan.Core.AsmCursorStep Koan.Core.AsmCursorStep.remaining_le Koan.Core.AsmCursorStep.preserves Koan.Core.consumeAsm_cursor (fingerprint := "14078303714733959938")
The remaining rows and the reversed trace either stay in place or change by one matched ordered act. This preserves a surrounding callback stack whenever an ordinary assembly act preserves its nesting.
:::

:::readable Koan.Core.consumeAsm_sound (fingerprint := "825293539059686333")
Every accepted returning or faulting step of the executable handler is an execution of the relational rule. Its consumed input and final trace agree with that rule.
:::
