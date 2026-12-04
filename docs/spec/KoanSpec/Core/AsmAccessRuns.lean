import VersoManual
import Koan.Core.AsmAccessRuns
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Fixed and possible worlds at matching accesses" =>

:::moduleDocs (fingerprint := "15275973261269089034")
:::

:::readable Koan.Core.AsmPathRefined Koan.Core.traceAsm_matched (fingerprint := "11798013798531237959")
If both executions reach this access with matching operands and capabilities, each outcome under a given world has a matching return or fault. Observable operations retain their recorded acts. Silent operations use the same consistent key.
:::

:::readable Koan.Core.asmNoWorld_matched (fingerprint := "13981422123333218230")
An execution without a supplied world chooses one witness for the whole run. Replaying at that witness gives inclusion across all worlds without enumerating their possible answers.
:::
