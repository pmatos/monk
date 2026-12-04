import VersoManual
import Koan.Core.AsmFinishRenaming
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Return values and persistent escapes after assembly" =>

:::moduleDocs (fingerprint := "10546511653804900886")
:::

:::readable Koan.Core.AsmHandlesUnder.drop Koan.Core.AsmHandlesUnder.append Koan.Core.AsmHandlesUnder.anyWritable (fingerprint := "285898689785118798")
Dropping temporary grants and keeping grants to new allocations preserve the position of each surviving handle. Both executions can expose pointers through a writable destination under the same conditions.
:::

:::readable Koan.Core.asmPoisoned_rename Koan.Core.asmPoisoned_renamed Koan.Core.asmEscapes_under Koan.Core.finishAsm_under (fingerprint := "5745848891015119927")
A renamed operand has the same poison status. Checking the typed result and deciding which allocations remain visible therefore return corresponding values and states.
:::
