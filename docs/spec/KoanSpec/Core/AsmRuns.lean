import VersoManual
import Koan.Core.AsmRuns
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "A world shared across core calls" =>

:::moduleDocs (fingerprint := "1398609486871606109")
:::

:::readable Koan.Core.AsmMachine Koan.Core.denoteAsm Koan.Core.asmRunAt Koan.Core.asmWithWorld (fingerprint := "14867731055447628231")
A whole function runs with one assembly oracle. Ordinary instructions use their memory rules, while an assembly instruction executes its typed request. An external declaration uses the chosen call handler and can share the same ordered trace.
:::

:::readable Koan.Core.asmMemoryRuns Koan.Core.hasAssembly Koan.Core.asmModuleRuns (fingerprint := "15464315063884152394")
Without a supplied world, external declarations retain their stand-in. The possible assembly answers range over whole runs, so a call cannot restart the keyed oracle. The module supplies its own layout, initial globals and callable symbol table.
:::

:::readable Koan.Core.Op.isAssembly Koan.Core.reachesAssembly Koan.Core.reachesAssembly_eq_false (fingerprint := "11396145764601180480")
An entry reaches assembly when it contains an `asm` instruction itself or a function that its calls may reach, by the call graph of the effect summaries, contains one. A sibling that cannot be called contributes nothing.
:::
