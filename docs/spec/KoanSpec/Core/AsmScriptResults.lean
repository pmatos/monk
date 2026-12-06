import VersoManual
import Koan.Core.AsmScriptResults
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Typed results of scripted assembly" =>

:::moduleDocs (fingerprint := "14506500609306575843")
:::

:::readable Koan.Core.asmVector Koan.Core.asmVector_values Koan.Core.asmVector? Koan.Core.asmVector?_values (fingerprint := "17772114357013431745")
A list of world values supplies a typed result vector when its type list matches the instruction. Passing through the vector preserves the values and their order.
:::

:::readable Koan.Core.consumeTypedAsm Koan.Core.consumeTypedAsm_cursor Koan.Core.consumeTypedAsm_sound (fingerprint := "16627035847576760173")
The typed responder carries the exact same cursor as its untyped validation step. Every successful return or program fault therefore has the same ordered trace and admissible memory result as the typed assembly relation.
:::
