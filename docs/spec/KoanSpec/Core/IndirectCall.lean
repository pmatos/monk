import VersoManual
import Koan.Core.IndirectCall
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Resolving a function pointer" =>

:::moduleDocs (fingerprint := "9407213024223258428")
:::

:::readable Koan.Core.indirectTarget Koan.Core.callable_of_indirectTarget (fingerprint := "2126303543266643347")
The first operand must designate the entry of a function in this module. The resolver checks both parameter and result types at the call site. Poison, absent provenance, a data allocation, a nonzero offset or a failed signature check gives immediate UB.
:::

:::readable Koan.StartAlloc.unplace Koan.StartAlloc.placedId_place_ge Koan.StartAlloc.unplace_place Koan.StartAlloc.unplace_placedId Koan.RunItems.placeFunctions (pin := Koan.StartAlloc.placedId) (fingerprint := "13719105552771797536")
A run places the starting allocations of every memory number that its naming sends to the same memory in one sequence of ids, so a function's id in the run's memory can exceed its id among the allocations of numbered memory 0. Undoing placement walks the starts in the same order: an id that a start of numbered memory 0 received gives that start's allocation, and an id that a start of another number received gives none. Placement never lowers an id, and undoing it returns the allocation placed there. A run's indirect call looks a function up through this inverse, by the ids that funcaddr gives.
:::

:::readable Koan.Core.indirectTarget_mono Koan.Core.indirectTarget_funcAt (fingerprint := "9155003895016605485")
A pointer produced by funcaddr selects the named function when its signature matches, under every naming of the run's memories, including one that sends several memory numbers to one memory. Refining a selector or admitting additional compatible names preserves a successful selection.
:::
