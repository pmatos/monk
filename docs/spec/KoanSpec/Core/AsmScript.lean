import VersoManual
import Koan.Core.AsmScript
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Ordered and keyed assembly responses" =>

:::moduleDocs (fingerprint := "9450917627849002693")
:::

:::readable Koan.Core.asmValueDecidableEq Koan.Core.asmKeyAgreementDecidable Koan.Core.AsmKey.Agrees.symm Koan.Core.AsmKey.Agrees.trans (fingerprint := "10160894454950370062")
Checking two keys compares their block, signature and operands and accepts permutations of the read allocations. Key agreement is symmetric and transitive.
:::

:::readable Koan.Core.AsmEntry Koan.Core.AsmOracle.ofTable Koan.Core.insertAsmEntry (fingerprint := "9754879096482381797")
A finite script defines a partial oracle. Looking up equivalent keys returns the same row. The reader rejects a second row for the same key even when its reads are ordered differently.
:::

:::readable Koan.Core.AsmResult Koan.Core.runAsmResponse Koan.Core.AsmStep Koan.Core.asmStep (fingerprint := "8133481780921253091")
The runtime either suspends with an ordered request or asks the keyed table. The resume operation validates the permitted write actions and typed result, or the permission for a program fault.
:::

:::readable Koan.Core.asmEnd Koan.Core.AsmStep.admits Koan.Core.asmStep_admits (fingerprint := "14969578312614121586")
The admitted executions of this suspension are exactly the relational assembly executions. An ordered response contributes one act, including when it faults. A keyed response contributes no act.
:::
