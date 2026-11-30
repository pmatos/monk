import VersoManual
import Koan.Text.LexPrint
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on attributes, locations and names,
which renders `Koan.Text.LexPrint` (ADR-2026-11-05-2012). Each block
explains declarations of that module and pins their fingerprint; the build
fails when the Lean changes under it.
-/

#doc (Manual) "Attributes, locations and names: readable blocks" =>

:::moduleDocs (fingerprint := "8475580378642482203")
:::

:::readable Koan.toString_string (fingerprint := "8085136495838143184")
*Lemma: a string, converted to a string, is itself.* The printer builds
some text with a conversion to a string, and this lets the proofs read the
text it gives as the string itself.
:::

:::readable Koan.Attr.spells Koan.Attr.spellsEach (pin := Koan.Attr.print) (pin := Koan.Attr.print.printList) (pin := Koan.Attr.tokens) (pin := Koan.Attr.tokens.tokensList) (fingerprint := "11627257591377433831")
*Theorems: a printed attribute spells its tokens.* For every
{ref "The-koan-specification--Text-format--Grammar"}[attribute] $`a`, or
type, whose
{ref "The-koan-specification--Text-format--Lexing-printed-text"}[tokens]
can all be written:

$$`\mathrm{spells}(\mathrm{print}(a), \mathrm{tokens}(a))`

where $`\mathrm{print}(a)` is the text that the
{ref "The-koan-specification--Text-format--The-canonical-printer"}[printer] writes for $`a`, and
$`\mathrm{spells}` is the relation of the section on
{ref "The-koan-specification--Text-format--Maximal-munch"}[maximal munch].

The printer writes a word, an integer, a string, a symbol and a float
literal as the spelling of its one token, and an application $`h(a_1, \dots, a_n)` as the
word $`h`, then `(`, the printed arguments with `, ` between them, and
`)`. So for every list of attributes whose tokens can all be written, the
printed attributes spell their tokens one by one; the two are proved
together, since an argument may itself be an application.
:::

:::readable Koan.Location.spells (pin := Koan.Location.print) (pin := Koan.Location.tokens) (fingerprint := "18168846853501778867")
*Theorem: a printed location spells its tokens.* For every
{ref "The-koan-specification--Abstract-syntax--Locations"}[location]
$`\mathit{loc}` whose tokens can all be written:

$$`\mathrm{spells}(\mathrm{print}(\mathit{loc}), \mathrm{tokens}(\mathit{loc}))`

The printer writes a location as `unknown`, `"file":line:col to line:col`,
`name("n")`, `callsite(@r at @r)`, `fused(@r, …)` or `derived(@r)`. A
range has no space around its colons: after the quoted file, a `:` is
punctuation, and after a line, the `:` that follows is not a name
character, so the line is read whole.
:::

:::readable Koan.spells_def Koan.spells_defs (pin := Koan.printDef) (pin := Koan.printDefs) (fingerprint := "10807934391044130226")
*Theorems: printed definitions spell their tokens.* For every dialect with
a {ref "The-koan-specification--Text-format--Grammar"}[text format]:

* every definition $`x : T` of a value whose tokens can all be written
  is printed as `%`, $`x`, `: ` and the type written as an attribute, and
  that text spells its tokens;
* every list of definitions whose tokens can all be written is printed
  with `, ` between them, and that text spells its tokens.
:::

:::readable Koan.spells_use (fingerprint := "5980354032070286445")
*Theorem: a use of a value spells its token.* For every
{ref "The-koan-specification--Abstract-syntax--Modules___-functions___-blocks-and-ops"}[name]
$`x`, `%` then $`x` spells $`\mathsf{value}~x`. The printer writes each
operand of an op and each argument of a successor this way.
:::

:::readable Koan.Succ.spells (pin := Koan.Succ.print) (pin := Koan.Succ.tokens) (fingerprint := "1699546827080752945")
*Theorem: a printed successor spells its tokens.* For every successor
$`\ell(a_1, \dots, a_n)` whose tokens can all be written: it is printed as
`^` then $`\ell` when $`n = 0`, and otherwise as `^`, $`\ell`, `(`, the
uses `%`$`a_i` with `, ` between them, and `)`; that text spells its
tokens.
:::

:::readable Koan.startsBoundary_spaceAttrs (fingerprint := "3677549442430216220")
*Theorem: attributes written after spaces start at the end of a token.*
For every list of attributes $`a^*`, the text that writes each attribute
after a space, $`\texttt{ }a_1\texttt{ }a_2\dots`, is empty or starts with
a space. Either way, put before characters that are
{ref "The-koan-specification--Text-format--Maximal-munch"}[at the end of a token],
it is at the end of a token too.
:::

:::readable Koan.spells_spaceAttrs (fingerprint := "9509051882636168054")
*Theorem: attributes written after spaces spell their tokens.* For every
list of attributes $`a^*` whose tokens can all be written, the text that
writes each attribute after a space spells the tokens of $`a_1`, then those
of $`a_2`, and so on: each space is dropped, and each attribute is read
whole, since what follows it starts with a space or is at the end of a
token.
:::

:::readable Koan.DialectItem.spells (pin := Koan.DialectItem.print) (pin := Koan.DialectItem.tokens) (fingerprint := "13991507328237665770")
*Theorem: a printed item of a dialect's kind spells its tokens before any
characters.* For every dialect with a
{ref "The-koan-specification--Text-format--Grammar"}[text format], every
indentation $`n` and every item $`i` of a dialect's kind whose tokens can
all be written, the item printed at indentation $`n` spells the tokens of
$`i` before any characters: its kind, its symbol, `(`, its parameters, `)`,
then `->` and its results when it has any, its attributes, `{` and `}`. The
indentation, the spaces and the line feeds are dropped, and the item ends
with a line feed, so it is read before whatever follows it.
:::
