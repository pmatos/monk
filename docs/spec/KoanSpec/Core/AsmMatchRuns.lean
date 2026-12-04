import VersoManual
import Koan.Core.AsmMatchRuns
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Assembly refinement under an allocation renaming" =>

:::moduleDocs (fingerprint := "12473799420835187829")
:::

:::readable Koan.Core.AsmPathUnder Koan.Core.traceAsm_under (fingerprint := "14958864339729142827")
Under matching access and capabilities, one fixed target world can be replayed by a fixed source world. Return values use the allocation renaming and visible acts agree. A genuine fault has the same reason.
:::

:::readable Koan.Core.asmNoWorld_under Koan.Core.asmNoWorld_access_under (fingerprint := "16799378108152675305")
Pairing worlds once for the run gives the possible-world result. The argument includes infinite answer spaces and preserves the same answer each time a silent key recurs. It assumes that every target world has a matching source world, which a renaming onto every allocation a target answer can name gives; a partial renaming does not (#157).
:::
