import VersoManual
import Koan.Core.FuncAddrText
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on addresses of functions in text, which
renders `Koan.Core.FuncAddrText` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Addresses of functions in text: readable blocks" =>

:::moduleDocs (fingerprint := "14084757961105628063")
:::

:::readable Koan.Core.funcAddrAttrs Koan.Core.decodeFuncAddr (fingerprint := "13008148061944319202")
*Definitions: how $`\mathsf{funcaddr}` is written and read.* The one
attribute of $`\mathsf{funcaddr}~f` is the symbol $`@f`. It reads back as
that op from no operands and one pointer result, of any memory $`N`. Every
other list of attributes, and every other shape of operands and results,
does not decode.
:::

:::readable Koan.Core.decodeFuncAddr_attrs Koan.Core.decodeFuncAddr_eq (fingerprint := "2942704161746990282")
*Theorems: $`\mathsf{funcaddr}` reads back.* Each
$`\mathsf{funcaddr}~f~N` reads back from its attribute, its empty operand
types and its result type, and an op that decodes from attributes and
types is a $`\mathsf{funcaddr}` whose own attribute and types they are.
:::
