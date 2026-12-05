import VersoManual
import Koan.Core.IndirectCall
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Resolving a function pointer" =>

:::moduleDocs (fingerprint := "12145383878617557125")
:::

:::readable Koan.Core.indirectTarget Koan.Core.callable_of_indirectTarget (fingerprint := "2126303543266643347")
The first operand must designate the entry of a function in this module. The resolver checks both parameter and result types at the call site. Poison, absent provenance, a data allocation, a nonzero offset or a failed signature check gives immediate UB.
:::

:::readable Koan.Core.indirectTarget_mono Koan.Core.indirectTarget_funcAddr (fingerprint := "18109043534431168841")
A pointer produced by funcaddr selects the named function when its signature matches. Refining a selector or admitting additional compatible names preserves a successful selection.
:::
