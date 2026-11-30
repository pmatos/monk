import VersoManual
import Koan.Core.RoundingText
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the rounding mode in text, which
renders `Koan.Core.RoundingText` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "The rounding mode in text: readable blocks" =>

:::moduleDocs (fingerprint := "17766987197130309664")
:::

:::readable Koan.Core.RoundingMode.word Koan.Core.decodeRoundingMode Koan.Core.roundAttr Koan.Core.decodeRound (fingerprint := "12760773537286517174")
*Definition: the rounding mode in text.* Each mode is written as its
name: $`\mathtt{rne}`, $`\mathtt{rna}`, $`\mathtt{rtp}`, $`\mathtt{rtn}`
and $`\mathtt{rtz}`, and a word names a mode only when it is one of
these five. An op that rounds with the mode $`r` carries one attribute,
$`\mathtt{round}(r)`, the word $`\mathtt{round}` applied to the mode's
word. Attributes read as a mode only when they are exactly one such
attribute: no attribute, $`\mathtt{round(RNE)}`, $`\mathtt{round()}`,
$`\mathtt{round(rne, rne)}`, the bare word $`\mathtt{rne}` and two
attributes do not.
:::

:::readable Koan.Core.decodeRoundingMode_word Koan.Core.word_of_decodeRoundingMode Koan.Core.decodeRound_roundAttr Koan.Core.eq_of_decodeRound Koan.Core.roundAttr_writable (fingerprint := "10789172919490924989")
*Theorems: the mode reads back.* Each mode reads back from its word, and
its word is the only one that names it. So each mode reads back from its
attribute, attributes that read as a mode are exactly that mode's
attribute, and the attribute is written as tokens.
:::
