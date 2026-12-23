import VersoManual
import Koan.Execution.CallbackDivergesSelf
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "A module compared with itself through a divergence" =>

:::moduleDocs (fingerprint := "11434993574811667005")
:::

:::readable Koan.CallbackWorld.Setting.self Koan.CallbackWorld.diverges_refines_self (fingerprint := "8967683184473062421")
The assumptions of the divergence proof can hold together. A module compared with itself, with no function renamed, under equality guards, the same tables and no black box, is a setting of the divergence proof, when its hooks obey their laws, a call enters its callee in one way, its ops and hooks have finitely many outcomes and the world's recorded answer determines its choice. Every diverging outcome of the module's entry is then refined by one of the same entry.
:::
