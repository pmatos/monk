import VersoManual
import Koan.Text.ReadDefs
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on definitions and successors read
back, which renders `Koan.Text.ReadDefs` (ADR-2026-11-05-2012). Each block
explains declarations of that module and pins their fingerprint; the build
fails when the Lean changes under it.
-/

#doc (Manual) "Definitions and successors read back: readable blocks" =>

:::moduleDocs (fingerprint := "6341259697410138522")
:::

:::readable Koan.Text.readDefType_reads (pin := Koan.Text.readDefType) (pin := Koan.Attr.IsType) (fingerprint := "2345123804948361593")
*Theorem: the type of a definition reads back.* For every dialect with a
{ref "The-koan-specification--Text-format--Grammar"}[text format], every
position $`p` and every definition $`x : T` such that
$`\mathrm{tyattr}(T)` is written as a type, the reader of the type of a
definition of $`x` at $`p`
{ref "The-koan-specification--Text-format--The-grammar-step"}[reads]
$`\texttt{:}~\mathrm{tokens}(\mathrm{tyattr}(T))` as the
{ref "The-koan-specification--Text-format--The-tree-that-the-grammar-reads"}[tree]
of $`x : T` before any token but `(`, up to positions.
:::

:::readable Koan.Text.readDef_reads (pin := Koan.Text.readDef) (pin := Koan.defTokens) (fingerprint := "4181771835559849456")
*Theorem: a definition reads back.* For every dialect with a text format
and every definition $`x : T` such that $`\mathrm{tyattr}(T)` is written as
a type, the reader of a definition reads its tokens,
$`\mathsf{value}~x~\texttt{:}~\mathrm{tokens}(\mathrm{tyattr}(T))`
(written as in the
{ref "The-koan-specification--Text-format--The-parser"}[parser]),
as the
tree of $`x : T` before any token but `(`, up to positions. A `(` after the
type would apply a type that is a word.
:::

:::readable Koan.Text.flatMap_comma_map (fingerprint := "13357967174772757327")
*Lemma: proof plumbing.* Two ways of writing a comma before the tokens of
each element of a list give the same tokens.
:::

:::readable Koan.Text.readDefs_reads (pin := Koan.Text.readDefs) (pin := Koan.defsTokens) (fingerprint := "2669550034209822469")
*Theorem: a list of definitions reads back.* For every dialect with a text
format and every list of one or more definitions $`x_i : T_i` such that
each $`\mathrm{tyattr}(T_i)` is written as a type, the reader of
definitions reads their tokens, separated by commas, as their trees before
any token but `(` and a comma, up to positions. A comma after the list
would continue it.
:::

:::readable Koan.Text.readSuccArgs_reads (pin := Koan.Text.readSuccArgs) (fingerprint := "10123651020084156873")
*Theorem: the values that a successor passes read back.* For every list of
one or more values $`a_1, \dots, a_n`, the reader of a successor's
arguments reads
$`\mathsf{value}~a_1~\texttt{,}~\dots~\texttt{,}~\mathsf{value}~a_n~\texttt{)}`
as $`a_1, \dots, a_n`, before any token.
:::

:::readable Koan.Text.Succ.reads (pin := Koan.Text.readSucc) (pin := Koan.Succ.tokens) (fingerprint := "4464754146999781117")
*Theorem: a successor reads back.* For every
{ref "The-koan-specification--Abstract-syntax--Modules___-functions___-blocks-and-ops"}[successor]
$`s`, the reader of a successor reads the tokens of $`s` as $`s` before
any token but `(`: its label, then, when it passes values, `(`, the values
separated by commas, and `)`. A `(` after a successor that passes nothing
would be read as its arguments.
:::

:::readable Koan.Text.EndsUses Koan.Text.EndsUses.ne (fingerprint := "18242645209560406698")
*Definition and lemma: what follows an op's operands and successors.* A
token _ends an op's uses_ when it is `{`, which starts a region, or a
location reference, which ends the op. No such token is a comma or `(`.
:::

:::readable Koan.Text.readMore_succs (pin := Koan.Text.readMore) (fingerprint := "11698473542256542157")
*Theorem: the successors after the first read back.* For every list of
successors $`s_1, \dots, s_n`, the reader of the rest of a list of
successors reads
$`\texttt{,}~\mathrm{tokens}(s_1)~\dots~\texttt{,}~\mathrm{tokens}(s_n)`
as $`s_1, \dots, s_n` before any token that ends an op's uses.
:::

:::readable Koan.Text.readMoreOperands_reads (pin := Koan.Text.readMoreOperands) (fingerprint := "779280773227259913")
*Theorem: the operands after the first, and the successors, read back.*
For every list of values $`v_1, \dots, v_m` and every list of successors
$`s_1, \dots, s_n`, the reader of the operands after the first reads

$$`\begin{aligned} & \texttt{,}~\mathsf{value}~v_1~\dots~\texttt{,}~\mathsf{value}~v_m \\ & \texttt{,}~\mathrm{tokens}(s_1)~\dots~\texttt{,}~\mathrm{tokens}(s_n) \end{aligned}`

as the operands $`v_1, \dots, v_m`, each at the empty position $`p_0`,
and the successors $`s_1, \dots, s_n`, before any token that ends an op's
uses, up to the operands' positions.
:::

:::readable Koan.Text.readOperands_reads (pin := Koan.Text.readOperands) (fingerprint := "11945924690895853153")
*Theorem: an op's operands and successors read back.* For every list of
values $`v_1, \dots, v_m` and every list of successors $`s_1, \dots, s_n`,
the reader of an op's operands and successors reads the tokens of the
operands, $`\mathsf{value}~v_i`, then those of the successors,
$`\mathrm{tokens}(s_j)`, all separated by commas, as the operands, each at
$`p_0`, and the successors, before any token that ends an op's uses, up to
the operands' positions. Either list may be empty, and so may both.
:::

:::readable Koan.Text.readOpLoc_reads (pin := Koan.Text.readOpLoc) (fingerprint := "2188886657807514223")
*Theorem: an op's location reference reads back.* For every location
reference $`r`, the reader of an op's location reference reads
$`\mathsf{locref}~r` as $`r`, before any token. It reads one token, so
nothing that follows can change what it reads.
:::
