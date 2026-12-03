import VersoManual
import Koan.Core.AsmPrimitive
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Typed assembly execution" =>

:::moduleDocs (fingerprint := "6225344849385315038")
:::

:::readable Koan.Core.typedAsm Koan.Core.asmMemoryStep (fingerprint := "14823446514406468778")
The traced primitive accepts a heterogeneous vector indexed by the operand types and checks the result vector against the instruction signature. Projecting one instruction into memory semantics quantifies over its legal responses and observes the resulting memory or program fault.
:::
