import VersoManual
import Koan.Core.AsmRuns
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "A world shared across core calls" =>

:::moduleDocs (fingerprint := "14632098514780426100")
:::

:::readable Koan.Core.AsmMachine Koan.Core.denoteAsm Koan.Core.asmRunAt Koan.Core.asmWithWorld (fingerprint := "10306991464879495599")
A whole function runs with one assembly oracle. Ordinary instructions use their memory rules, while an assembly instruction executes its typed request. An external declaration uses the chosen call handler and can share the same ordered trace.
:::

:::readable Koan.Core.asmMemoryRuns Koan.Core.hasAssembly Koan.Core.asmModuleRuns (fingerprint := "5119339263177937300")
Without a supplied world, external declarations retain their stand-in. The possible assembly answers range over whole runs, so a call cannot restart the keyed oracle. The module supplies its own layout, initial globals and callable symbol table.
:::

:::readable Koan.Core.Op.isAssembly Koan.Core.reachesAssembly Koan.Core.reachesAssembly_eq_false (fingerprint := "13970677047612587367")
An entry reaches assembly when it contains an `asm` instruction itself or a function that its calls may reach, by the call graph of the effect summaries, contains one. A sibling that cannot be called contributes nothing, unless an indirect call is in reach: it may select any function of the table, so then every function counts.
:::
