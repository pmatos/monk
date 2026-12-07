import VersoManual
import Koan.Core.IndirectCallText
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "The syntax of indirect calls" =>

:::moduleDocs (fingerprint := "16691493031137943815")
:::

:::readable Koan.Core.indirectCallAttrs Koan.Core.matchesCallTypes Koan.Core.decodeIndirectCall (fingerprint := "16159903440682525178")
An indirect call spells its parameter and result types in two attributes. Its first operand is a pointer in memory zero. The decoder compares the remaining operands and the definitions against the stated types, in order.
:::

:::readable Koan.Core.tailCallAttrs Koan.Core.decodeTailCallIndirect (fingerprint := "9088251639046412142")
An indirect tail call binds nothing, so it spells only its parameter types, in one attribute. Its first operand is a pointer in memory zero. The decoder compares the remaining operands against the stated types, in order, and admits no definition.
:::
