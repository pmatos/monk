import VersoManual
import Koan.Core.StoreTextLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on stores reading back, which renders
`Koan.Core.StoreTextLaws` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Stores read back: readable blocks" =>

:::moduleDocs (fingerprint := "7616595778519422658")
:::

:::readable Koan.Core.decodeStore_loadAttrs Koan.Core.decodeStore_storePtr Koan.Core.decodeStore_storeFloat Koan.Core.decodeStore_eq Koan.Core.decodeStore_volatileAttrs (pin := Koan.Core.decodeStore) (pin := Koan.Core.loadAttrs) (fingerprint := "3573162400471266713")
*Theorems: every $`\mathsf{store}` reads back from its spelling, and only
from it.* For every ordering $`o`, width $`W`, alignment $`a`, memories
$`N` and $`M` and format $`\mathsf{float}\langle e,m \rangle`, valid or
not:

$$`\mathrm{decodestore}(\mathrm{loadattrs}(o, a), [\mathsf{i}W, \mathsf{ptr}\langle N \rangle], []) = \mathsf{store}_N~o~W~a`

$$`\mathrm{decodestore}(\mathrm{loadattrs}(o, a), [\mathsf{ptr}\langle M \rangle, \mathsf{ptr}\langle N \rangle], []) = \mathsf{store}_N~o~\mathsf{ptr}\langle M \rangle~a`

$$`\mathrm{decodestore}(\mathrm{loadattrs}(o, a), [\mathsf{float}\langle e,m \rangle, \mathsf{ptr}\langle N \rangle], []) = \mathsf{store}_N~o~\mathsf{float}\langle e,m \rangle~a`

And if $`\mathrm{decodestore}(a^*, t^*, r^*) = op`, then $`op` is named
`store`, its attributes are $`a^*`, it has the operand types $`t^*` and the
result types $`r^*`. Its attributes are those of a load, which are
{ref "The-koan-specification--Text-format--Loads-read-back"}[written as tokens].
These are the cases of $`\mathsf{store}` in the
{ref "The-koan-specification--Text-format--The-core-dialect___s-text-is-lawful"}[laws of the core dialect's text].
The same round trip holds with the volatile marker at each scalar type.
:::
