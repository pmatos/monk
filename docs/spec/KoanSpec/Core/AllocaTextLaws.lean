import VersoManual
import Koan.Core.AllocaTextLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on how stack allocation reads back,
which renders `Koan.Core.AllocaTextLaws` (ADR-2026-11-05-2012). Each block
explains declarations of that module and pins their fingerprint; the build
fails when the Lean changes under it.
-/

#doc (Manual) "Stack allocation reads back: readable blocks" =>

:::moduleDocs (fingerprint := "14296797020424384819")
:::

:::readable Koan.Core.Ty.decodeAny_attr Koan.Core.Ty.attr_decodeAny (pin := Koan.Core.Ty.decodeAny) (pin := Koan.Core.Ty.attr) (fingerprint := "18344974622864028863")
*Theorems: every core type reads back with no bound, and only from its
spelling.* For every core type $`t`, valid or not,
$`\mathrm{decodety}^\infty(\mathrm{tyattr}(t)) = t`. And for every
attribute $`a`, if $`\mathrm{decodety}^\infty(a) = t`, then
$`\mathrm{tyattr}(t) = a`. So $`\mathsf{i0}`, $`\mathsf{i16777216}` and
every other type that validation rejects still reads back from how it is
written.
:::

:::readable Koan.Core.word_of_decodeKind Koan.Core.decodeAlign_toList Koan.Core.toList_of_decodeAlign (pin := Koan.Core.decodeKind) (pin := Koan.Core.decodeAlign) (fingerprint := "13299414839491475639")
*Theorems: a kind and an alignment read back only from their spelling.*
The word that names a kind is that kind's word. An alignment, none or
$`a`, reads back from how it is written, nothing or $`\mathtt{align}(a)`,
and only from it.
:::

:::readable Koan.Core.decodeAlloca_allocaAttrs Koan.Core.decodeAlloca_eq (pin := Koan.Core.decodeAlloca) (pin := Koan.Core.allocaAttrs) (fingerprint := "1058419372564558155")
*Theorems: every $`\mathsf{alloca}` reads back from its spelling, and only
from it.* For every kind $`k`, type $`t`, count $`c`, alignment $`a` and
memory $`N`, valid or not:

$$`\mathrm{decodealloca}(\mathrm{allocaattrs}(k, t, c, a), \epsilon, \mathsf{ptr}\langle N \rangle) = \mathsf{alloca}_N~k~t~c~a`

And if $`\mathrm{decodealloca}(a^*, t^*, r^*) = o`, then $`o` is named
`alloca`, its attributes are $`a^*`, it has the operand types $`t^*` and
the result types $`r^*`. These are the cases of $`\mathsf{alloca}` in the
{ref "The-koan-specification--Text-format--The-core-dialect___s-text-is-lawful"}[laws of the core dialect's text].
:::

:::readable Koan.Core.Ty.attr_writable Koan.Core.allocaAttrs_writable (pin := Koan.Attr.Writable) (fingerprint := "1364354756313436960")
*Theorems: a type and the attributes of $`\mathsf{alloca}` are written as
tokens.* Every core type is written as a word or as a word applied to
integers, which the
{ref "The-koan-specification--Text-format--Tokens"}[lexer] reads as one
attribute, and so are the word of a kind, a count and
$`\mathtt{align}(a)`.
:::
