import VersoManual
import Koan.Core.AsmOrdinaryFinite
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Finite ordinary memory runs" =>

:::moduleDocs (fingerprint := "17107620851482768399")
:::

:::readable Koan.Core.Op.effects_touchesNoMemory Koan.Core.Op.touchesMemory_false Koan.Core.reachesNoMemory Koan.Core.reachesNoMemory_of_all (fingerprint := "809197991040897279")
Effect declarations identify functions whose transitive callees leave memory untouched. When an indirect call is in reach, it may select any function of the table, so every function of the table must leave memory untouched. Operations that consult an assembly world require their separate semantics and are excluded by the entry’s reachability condition.
:::

:::readable Koan.Core.ordinary_opsIgnoreMemory Koan.Core.ordinary_opsFinite (fingerprint := "17889408725473240447")
In the ordinary projection, executions preserve memories outside their effects and each operation has finitely many outcomes. An indirect call selects its callee as the full interpreter does: from the module table, without touching memory, with at most one choice. This gives callee replacement for the entries that use this projection.
:::
