import VersoManual
import Koan.Execution.ReachOp
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Which instructions an entry can execute" =>

:::moduleDocs (fingerprint := "5956190880224879344")
:::

:::readable Koan.Func.hasOp Koan.SymbolTable.reachesOp Koan.SymbolTable.reachesOp_eq_false (fingerprint := "15513099716754336699")
An entry can reach an operation when it contains that operation itself or a transitive callee contains it. A disconnected definition in the same symbol table contributes no sites to the entry.
:::

:::readable Koan.StaticReach Koan.StaticReach.quiet Koan.StaticReach.callee Koan.Func.run_map_of_no_reachable_op (fingerprint := "7507762316090842480")
For a dialect whose calls identify their target by name, each call from a reachable function stays within the computed set. Interpreters that agree on ordinary instructions consequently agree on an entry whose reachable functions contain no exceptional site.
:::
