import VersoManual
import Koan.Execution.ReachOp
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Which instructions an entry can execute" =>

:::moduleDocs (fingerprint := "16561793295282601412")
:::

:::readable Koan.Func.hasOp Koan.Func.picks Koan.SymbolTable.reachesPick Koan.SymbolTable.reachesOp Koan.SymbolTable.any_func?_eq_false Koan.SymbolTable.reachesOp_eq_false (fingerprint := "7061022411792163562")
An entry can reach an operation when it contains that operation itself or a transitive callee contains it. A named call adds its callee. An indirect call may select any function of the table, so once the entry or a named callee contains one, every function of the table contributes its sites. Otherwise a disconnected definition in the same symbol table contributes no sites to the entry.
:::

:::readable Koan.StaticReach Koan.StaticReach.quiet Koan.StaticReach.reachesPick Koan.StaticReach.callee Koan.Func.run_map_of_no_reachable_op (fingerprint := "11156413726019491809")
Each call from a reachable function stays within the computed set: a named call reaches its callee, and an indirect call puts every function of the table in the set. Interpreters that agree on ordinary instructions consequently agree on an entry whose reachable functions contain no exceptional site.
:::
