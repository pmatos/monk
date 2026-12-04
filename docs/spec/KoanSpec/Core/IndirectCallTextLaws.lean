import VersoManual
import Koan.Core.IndirectCallTextLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Indirect call signatures read back" =>

:::moduleDocs (fingerprint := "16501274130333824879")
:::

:::readable Koan.Core.matchesCallTypes_iff Koan.Core.decodeIndirectCall_attrs Koan.Core.decodeIndirectCall_eq Koan.Core.indirectCallAttrs_writable (fingerprint := "3208355192453671119")
Printing a signature provides precisely the attributes that its decoder accepts. Successful decoding identifies the selector type, argument types and result types, and those attributes can be written as Koan text.
:::
