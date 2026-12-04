import VersoManual
import Koan.Core.AsmCapabilities
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Matching writable and allocatable assembly views" =>

:::moduleDocs (fingerprint := "5401070457162102125")
:::

:::readable Koan.Core.AsmMemoryUnder Koan.Core.AsmStateUnder Koan.Core.AsmCapabilitiesUnder (fingerprint := "2610983847304300164")
Corresponding live blocks agree on their observable shape, contents and constness. Capability agreement requires each permitted finite sequence of memory actions on the target to be replayable by the source under the same renaming.
:::

:::readable Koan.Core.AsmCapabilitiesUnder.readOnly Koan.Core.AsmCapabilitiesUnder.state Koan.Core.AsmCapabilitiesUnder.step Koan.Core.AsmMemoryUnder.writable (fingerprint := "5042109808525010726")
A block with empty write and allocation sets cannot change memory. For a block with effects, taking one action preserves the agreement needed to replay later actions. A corresponding block has the same writable status.
:::
