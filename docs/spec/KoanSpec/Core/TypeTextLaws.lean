import VersoManual
import Koan.Core.TypeTextLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the core types in text, which
renders `Koan.Core.TypeTextLaws` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "The core types in text are lawful: readable blocks" =>

:::moduleDocs (fingerprint := "9093778869701044768")
:::

:::readable Koan.Core.toList_int_attr (fingerprint := "2552526595169716876")
*Theorem: how the integer type is spelt.* For every width $`N`, the
characters of the word that writes $`\mathsf{i}N` are `i` followed by the
decimal digits of $`N`. The proofs below read the width back through it.
:::

:::readable Koan.Core.aliasFormat_of_floatAlias Koan.Core.floatAlias_of_aliasFormat Koan.Core.Ty.decode_alias Koan.Core.Ty.decode_float (pin := Koan.Core.floatAlias) (pin := Koan.Core.aliasFormat) (pin := Koan.Core.decodeFloat) (fingerprint := "5739796747016108912")
*Theorems: a float format and its alias name each other, and each float
spelling reads back.* For every format $`(e, m)` and word $`n`,
$`\mathrm{alias}(e, m) = n` exactly when $`\mathrm{format}(n) = (e, m)`.
So the word $`n` reads back as $`\mathsf{float}\langle e,m \rangle`. And
when $`(e, m)` has no alias and $`1 + e + m \le 16{,}777{,}215`,
$`\texttt{float}(e, m)` reads back as
$`\mathsf{float}\langle e,m \rangle`.
:::

:::readable Koan.Core.Ty.decode_ptr Koan.Core.Ty.decode_attr Koan.Core.Ty.attr_decodeFloat Koan.Core.Ty.attr_decodePtr Koan.Core.Ty.attr_decode (pin := Koan.Core.maxWidth) (pin := Koan.Core.maxMemory) (pin := Koan.Core.decodePtr) (pin := Koan.Core.Ty.Valid) (pin := Koan.Core.Ty.attr) (pin := Koan.Core.Ty.decode) (fingerprint := "13157011563538618951")
*Theorems: every valid core type reads back, and a type reads back only
from its spelling.* A core type is
{ref "The-koan-specification--Validation--Core-rules"}[valid] when it is
$`\mathsf{i}N` with $`1 \le N \le 16{,}777{,}215`, or
$`\mathsf{float}\langle e,m \rangle` with $`e \ge 2`, $`m \ge 1` and
$`1 + e + m \le 16{,}777{,}215`, or $`\mathsf{ptr}\langle N \rangle` with
$`N \le 16{,}777{,}215`. For every valid core type $`t`,
$`\mathrm{decodety}(\mathrm{tyattr}(t)) = t`: in particular
$`\mathsf{ptr}\langle N \rangle` for every memory
$`1 \le N \le 16{,}777{,}215`, written $`\texttt{ptr}(N)`. And for every attribute $`a` and type
$`t`, if $`\mathrm{decodety}(a) = t` then $`\mathrm{tyattr}(t) = a`: in
particular, a format that $`\texttt{float}(e, m)` reads back as is
written $`\texttt{float}(e, m)`, since one with an alias does not decode
from it, and a pointer type that $`\texttt{ptr}(N)` reads back as is
written $`\texttt{ptr}(N)`, since $`\texttt{ptr}(0)` does not decode.

These are the third and fourth laws of a lawful text, which the
{ref "The-koan-specification--Text-format--The-core-dialect___s-text-is-lawful"}[next section]
puts together. The first needs the width to be at most 16,777,215, since a
wider type does not read back.
:::

:::readable Koan.Core.Ty.attr_isType (pin := Koan.isWord) (fingerprint := "16822890115372666933")
*Theorem: every valid core type is written as a type.* For every valid
core type $`t`, $`\mathrm{tyattr}(t)` is written as a type: a word, as
$`\mathsf{i}N`, every alias and $`\texttt{ptr}` are, the word
$`\texttt{float}` applied to two integers, or the word $`\texttt{ptr}`
applied to one. This is the type's part of the last laws of a lawful
text.
:::
