import VersoManual
import Koan.Core.AsmRenaming
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Renaming assembly requests and answers" =>

:::moduleDocs (fingerprint := "9865931587157416693")
:::

:::readable Koan.Core.asmRenamePtr Koan.Core.asmRenameValue Koan.Core.asmRenameUnit Koan.Core.AsmRead.rename Koan.Core.AsmKey.rename Koan.Core.AsmKey.Under (fingerprint := "13337959878694450144")
Renaming translates pointer allocation identities in operands and readable units while preserving offsets and poison. The correspondence between keys includes the selected instruction and its read contents.
:::

:::readable Koan.Core.AsmRef.rename Koan.Core.AsmRef.renameOptional Koan.Core.AsmUnit.rename Koan.Core.AsmAction.rename Koan.Core.AsmValue.rename Koan.Core.AsmAnswer.rename Koan.Core.AsmResponse.rename (fingerprint := "9992430906525547730")
Responses translate existing allocation identities and keep references to allocations created earlier by that response in chronological order. Each action and returned value uses the same translation.
:::

:::readable Koan.Core.AsmOracle.Matches Koan.Core.AsmOracle.Matches.answer Koan.Core.AsmHandlesUnder Koan.Core.AsmAccessUnder (fingerprint := "8478980209238331003")
A fixed source oracle and its target counterpart give corresponding replies to corresponding keys. At an executed instruction the typed operands, ordered event or silent key, and the handles obtained by granting access must agree under an injective renaming.
:::
