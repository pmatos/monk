import VersoManual
import Koan.Core.LoadTextLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on loads reading back, which renders
`Koan.Core.LoadTextLaws` (ADR-2026-11-05-2012). Each block explains declarations of
that module and pins their fingerprint; the build fails when the Lean
changes under it.
-/

#doc (Manual) "Loads read back: readable blocks" =>

:::moduleDocs (fingerprint := "17378002474863192705")
:::

:::readable Koan.Core.word_of_decodeOrdering Koan.Core.decodeAccess_loadAttrs Koan.Core.loadAttrs_of_decodeAccess Koan.Core.decodeLoad_loadAttrs Koan.Core.decodeLoad_loadPtr Koan.Core.decodeLoad_loadFloat Koan.Core.decodeLoad_eq (pin := Koan.Core.decodeLoad) (pin := Koan.Core.loadAttrs) (fingerprint := "7971517442677330840")
*Theorems: every $`\mathsf{load}` reads back from its spelling, and only
from it.* The word that names an ordering is that ordering's word, and the
attributes of a load read back as its ordering and its alignment, and are
theirs only. For every ordering $`o`, width $`W`, alignment $`a`,
memories $`N` and $`M` and format $`\mathsf{float}\langle e,m \rangle`,
valid or not:

$$`\mathrm{decodeload}(\mathrm{loadattrs}(o, a), \mathsf{ptr}\langle N \rangle, \mathsf{i}W) = \mathsf{load}_N~o~W~a`

$$`\mathrm{decodeload}(\mathrm{loadattrs}(o, a), \mathsf{ptr}\langle N \rangle, \mathsf{ptr}\langle M \rangle) = \mathsf{load}_N~o~\mathsf{ptr}\langle M \rangle~a`

$$`\mathrm{decodeload}(\mathrm{loadattrs}(o, a), \mathsf{ptr}\langle N \rangle, \mathsf{float}\langle e,m \rangle) = \mathsf{load}_N~o~\mathsf{float}\langle e,m \rangle~a`

And if $`\mathrm{decodeload}(a^*, t^*, r^*) = op`, then $`op` is named
`load`, its attributes are $`a^*`, it has the operand types $`t^*` and the
result types $`r^*`. These are the cases of $`\mathsf{load}` in the
{ref "The-koan-specification--Text-format--The-core-dialect___s-text-is-lawful"}[laws of the core dialect's text].
:::

:::readable Koan.Core.loadAttrs_writable (pin := Koan.Attr.Writable) (fingerprint := "13458205436653953261")
*Theorem: the attributes of $`\mathsf{load}` are written as tokens.* The
word of an ordering is a word, and $`\mathtt{align}(a)` a word applied to
an integer, which the
{ref "The-koan-specification--Text-format--Tokens"}[lexer] reads as one
attribute each.
:::
