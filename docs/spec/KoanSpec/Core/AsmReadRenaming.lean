import VersoManual
import Koan.Core.AsmReadRenaming
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Reading corresponding assembly replies" =>

:::moduleDocs (fingerprint := "6287881956998842006")
:::

:::readable Koan.Core.AsmHandlesUnder.get Koan.Core.AsmHandlesUnder.readPtr Koan.Core.AsmHandlesUnder.readValue Koan.Core.AsmHandlesUnder.readValues Koan.Core.AsmHandlesUnder.readReply (fingerprint := "5272180238445385878")
Looking up a public handle and reconstructing its program pointer commute with the renaming. Reading a complete response checks the same types and returns corresponding typed values.
:::
