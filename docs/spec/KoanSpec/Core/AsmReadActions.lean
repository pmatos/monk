import VersoManual
import Koan.Core.AsmReadActions
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Replaying assembly memory actions" =>

:::moduleDocs (fingerprint := "10962634878225142828")
:::

:::readable Koan.Core.AsmSameMem Koan.Core.AsmSameMem.replace Koan.Core.AsmSameMem.set Koan.Core.AsmSameMem.alloc Koan.Core.AsmSameMem.store (fingerprint := "5044249456337442363")
Equal allocations of an unaffected memory remain equal when both executions run a matching update. Allocations and stores operate at corresponding positions.
:::

:::readable Koan.Core.AsmReadsMatch Koan.Core.AsmReadsMatch.refl Koan.Core.AsmReadsMatch.trans Koan.Core.AsmReadsMatch.extRight (fingerprint := "15973836505277679645")
The replay compares final units individually. Each pair either agrees, or each side retains the unit it had before this operation. This relation composes across successive memory actions.
:::

:::readable Koan.Core.AsmReadsMatch.alloc Koan.Core.AsmReadsMatch.store Koan.Core.AsmReadsMatch.freeShape Koan.Core.AsmReadsMatch.freeUnit Koan.Core.AsmReadsMatch.free (fingerprint := "14096343276145513481")
An allocation starts with the same fresh units on both sides. A matching store replaces the same units; freeing a block changes liveness and preserves its unit data.
:::

:::readable Koan.Core.asmPermitted_congr Koan.Core.asmFree_live Koan.Core.asmAction_replay Koan.Core.asmActions_replay (fingerprint := "4225200182894838764")
World action checks depend on accessible handles, permissions, bounds and allocation shapes. A permitted action can therefore be replayed after changing unread units. Replaying a list preserves the whole sequence and its final correspondence.
:::
