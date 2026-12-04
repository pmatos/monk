import VersoManual
import Koan.Core.AsmAnswerRenaming
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Replaying ordered and keyed assembly responses" =>

:::moduleDocs (fingerprint := "14304704313508328686")
:::

:::readable Koan.Core.answerAsm_under Koan.Core.keyedActions_under Koan.Core.answerPureAsm_under (fingerprint := "8109307446450383034")
The ordered response supplies public handles directly. The keyed response first resolves translated allocation references. Both paths replay the permitted actions in order and return matching values and end states.
:::
