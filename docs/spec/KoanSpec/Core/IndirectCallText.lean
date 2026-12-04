import VersoManual
import Koan.Core.IndirectCallText
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "The syntax of indirect calls" =>

:::moduleDocs (fingerprint := "15543645004597026014")
:::

:::readable Koan.Core.indirectCallAttrs Koan.Core.matchesCallTypes Koan.Core.decodeIndirectCall (fingerprint := "16159903440682525178")
An indirect call spells its parameter and result types in two attributes. Its first operand is a pointer in memory zero. The decoder compares the remaining operands and the definitions against the stated types, in order.
:::
