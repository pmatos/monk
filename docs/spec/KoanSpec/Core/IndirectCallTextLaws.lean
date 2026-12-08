import VersoManual
import Koan.Core.IndirectCallTextLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Indirect call signatures read back" =>

:::moduleDocs (fingerprint := "9361100156650998596")
:::

:::readable Koan.Core.matchesCallTypes_iff Koan.Core.decodeIndirectCall_attrs Koan.Core.decodeIndirectCall_eq Koan.Core.indirectCallAttrs_writable (fingerprint := "3208355192453671119")
Printing a signature provides precisely the attributes that its decoder accepts. Successful decoding identifies the selector type, argument types and result types, and those attributes can be written as Koan text.
:::

:::readable Koan.Core.decodeTailCallIndirect_attrs Koan.Core.decodeTailCallIndirect_eq Koan.Core.tailCallAttrs_writable (fingerprint := "16374931802321356604")
Printing an indirect tail call's parameters provides precisely the attribute that its decoder accepts, at a pointer in memory zero and with no definition. Successful decoding identifies the selector type and the argument types, and the attribute can be written as Koan text.
:::
