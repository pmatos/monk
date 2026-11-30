import VersoManual
import Koan.Text.LexLayout
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on spaces, line feeds and lists, which
renders `Koan.Text.LexLayout` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Spaces, line feeds and lists: readable blocks" =>

:::moduleDocs (fingerprint := "14288394298293454348")
:::

:::readable Koan.Text.SpellsAny Koan.Text.Spells.nil (pin := Koan.Text.Lexes) (pin := Koan.Text.Spells) (fingerprint := "2747164992532308533")
*Definition and theorem: spelling tokens before any characters.* The
characters $`s` spell the tokens $`t` _before any characters_,
$`\mathrm{spells}_{\mathrm{any}}(s, t)`, when $`s` followed by any
characters that {ref "The-koan-specification--Text-format--Maximal-munch"}[lex to] $`u` lexes to $`t~u`:

$$`\begin{aligned} \mathrm{spells}_{\mathrm{any}}(s, t) \iff\ & \forall c, u.\ \mathrm{lexes}(c, u) \\ & \implies \mathrm{lexes}(s~c, t~u) \end{aligned}`

It is the relation {ref "The-koan-specification--Text-format--Maximal-munch"}[spells] without the condition that $`c` be
{ref "The-koan-specification--Text-format--Maximal-munch"}[at the end of a token],
and holds for text that ends with punctuation or whitespace. Every line,
block, region, item and module that the printer writes ends with a line
feed or a `}`, so each is read whatever follows it.

*Theorem:* the empty text spells no tokens,
$`\mathrm{spells}(\epsilon, \epsilon)`.
:::

:::readable Koan.Text.StartsBoundary Koan.Text.startsBoundary_cons (pin := Koan.Text.Boundary) (fingerprint := "9852718904330742911")
*Definition and theorem: text that keeps a boundary.* The characters $`s`
_keep a boundary_, $`\mathrm{keeps}(s)`, when $`s` followed by any
characters at the end of a token is at the end of a token too:

$$`\begin{aligned} & \mathrm{keeps}(s) \iff \forall c.\ \mathrm{boundary}(c) \\ & \quad \implies \mathrm{boundary}(s~c) \end{aligned}`

So $`s` is empty or starts with a character that is not a name character.
*Theorem:* for every character $`a` that is not a name character and all
characters $`s`, $`\mathrm{keeps}(a~s)`.
:::

:::readable Koan.Text.Spells.append Koan.Text.SpellsAny.append_any Koan.Text.Spells.append_any (fingerprint := "17593811162775840143")
*Theorems: two texts side by side.* For all characters $`a` and $`b` and
tokens $`t_a` and $`t_b`:

* if $`\mathrm{spells}(a, t_a)`, $`\mathrm{spells}(b, t_b)` and
  $`\mathrm{keeps}(b)`, then $`\mathrm{spells}(a~b, t_a~t_b)`;
* if $`\mathrm{spells}_{\mathrm{any}}(a, t_a)` and
  $`\mathrm{spells}_{\mathrm{any}}(b, t_b)`, then
  $`\mathrm{spells}_{\mathrm{any}}(a~b, t_a~t_b)`;
* if $`\mathrm{spells}(a, t_a)`, $`\mathrm{spells}_{\mathrm{any}}(b, t_b)`,
  and $`b~c` is at the end of a token for all characters $`c`, then
  $`\mathrm{spells}_{\mathrm{any}}(a~b, t_a~t_b)`.

The condition on $`b` is where maximal munch shows: a text that may end in
the middle of a name must be followed by one that cannot continue it.
:::

:::readable Koan.Text.Spells.space Koan.Text.SpellsAny.space Koan.Text.SpellsAny.lf Koan.Text.SpellsAny.nil (fingerprint := "1941377882605491273")
*Theorems: whitespace in front of a text.* For all characters $`s` and
tokens $`t`:

* if $`\mathrm{spells}(s, t)`, a space then $`s` spells $`t`;
* if $`\mathrm{spells}_{\mathrm{any}}(s, t)`, a space then $`s` spells
  $`t` before any characters;
* if $`\mathrm{spells}_{\mathrm{any}}(s, t)`, a line feed then $`s`
  spells $`t` before any characters.

And the empty text spells no tokens before any characters,
$`\mathrm{spells}_{\mathrm{any}}(\epsilon, \epsilon)`.
:::

:::readable Koan.Text.toList_indent Koan.Text.SpellsAny.indent (pin := Koan.indent) (fingerprint := "12414015029022571370")
*Theorems: indentation is dropped.* The
{ref "The-koan-specification--Text-format--The-canonical-printer"}[printer's]
indentation by $`n` is $`n` spaces. So, for all characters $`s`, tokens
$`t` and every $`n`, if $`\mathrm{spells}_{\mathrm{any}}(s, t)`, the
indentation by $`n` then $`s` spells $`t` before any characters.
:::

:::readable Koan.Text.Spells.punct Koan.Text.SpellsAny.punct_any (fingerprint := "11961686951743215947")
*Theorems: punctuation in front of a text.* Let $`t` be a punctuation
token whose spelling is the character $`a` followed by the characters $`l`
($`l` is empty but for $`\texttt{->}`). For all characters $`s` and tokens
$`u`:

* if $`\mathrm{spells}(s, u)`, then $`\mathrm{spells}(a~l~s, t~u)`;
* if $`\mathrm{spells}_{\mathrm{any}}(s, u)`, then
  $`\mathrm{spells}_{\mathrm{any}}(a~l~s, t~u)`.
:::

:::readable Koan.Text.Spells.comma Koan.Text.SpellsAny.lbrace Koan.Text.SpellsAny.rbrace Koan.Text.SpellsAny.rparen Koan.Text.SpellsAny.colon Koan.Text.SpellsAny.lparen Koan.Text.SpellsAny.eq (fingerprint := "17161165361750803677")
*Theorems: each punctuation character in front of a text.* For all
characters $`s` and tokens $`u`: if $`\mathrm{spells}(s, u)`, then `,`
then $`s` spells $`\texttt{,}~u`. If
$`\mathrm{spells}_{\mathrm{any}}(s, u)`, then `{` then $`s` spells
$`\texttt{\{}~u` before any characters, and so do `}`, `)`, `:`, `(` and
`=` with their tokens. These are the cases of the previous theorems that
the proofs use.
:::

:::readable Koan.Text.Spells.tok_any (fingerprint := "129330512224228916")
*Theorem: a token in front of a text that is read before any characters.*
For every token $`t` that
{ref "The-koan-specification--Text-format--Lexing-printed-text"}[can be written], characters $`s` and tokens $`u`:
if $`\mathrm{spells}_{\mathrm{any}}(s, u)`, and $`s~c` is at the end of a
token for all characters $`c`, then
$`\mathrm{spells}_{\mathrm{any}}(\mathrm{spell}(t)~s, t~u)`, where
$`\mathrm{spell}(t)` is the spelling of $`t`.
:::

:::readable Koan.Text.spells_word (fingerprint := "16726685443495482817")
*Theorem: a word spells its token.* For every
{ref "The-koan-specification--Abstract-syntax--Modules___-functions___-blocks-and-ops"}[word]
$`w`, $`\mathrm{spells}(w, \mathsf{word}~w)`: the case of
{ref "The-koan-specification--Text-format--Escapes-and-quoted-symbols"}[every token]
that the printer uses for an op's name.
:::

:::readable Koan.Text.Lexes.punct Koan.Text.Lexes.lparen Koan.Text.Lexes.rparen Koan.Text.Lexes.lbrace Koan.Text.Lexes.rbrace Koan.Text.Lexes.colon Koan.Text.Lexes.eq Koan.Text.Lexes.arrow (fingerprint := "4810014062151683713")
*Theorems: punctuation, read from the first character.* For every
punctuation token $`t` whose spelling is the characters $`p`, and all
characters $`c` and tokens $`u` with $`\mathrm{lexes}(c, u)`:
$`\mathrm{lexes}(p~c, t~u)`. The cases for `(`, `)`, `{`, `}`, `:`, `=`
and `->` follow.
:::

:::readable Koan.Text.Lexes.tok Koan.Text.Lexes.word Koan.Text.Lexes.value Koan.Text.Lexes.label Koan.Text.Lexes.sym Koan.Text.Lexes.locRef Koan.Text.Lexes.nat Koan.Text.Lexes.quote Koan.Text.Lexes.lit (pin := Koan.Location.limit) (fingerprint := "9798620234412474520")
*Theorems: a token, read from the first character.* For every token $`t`
that {ref "The-koan-specification--Text-format--Lexing-printed-text"}[can be written], whose spelling is the characters $`p`, and all
characters $`c` with $`\mathrm{boundary}(c)` and tokens $`u` with
$`\mathrm{lexes}(c, u)`: $`\mathrm{lexes}(p~c, t~u)`. The cases that the
proofs use, under the same conditions on $`c` and $`u`:

* a word $`w` lexes to $`\mathsf{word}~w`, which covers the words that
  the printer writes as they are, such as `func`, `locs` and `to`;
* for a name $`x`, `%` then $`x` lexes to $`\mathsf{value}~x`, and `^`
  then $`x` to $`\mathsf{label}~x`;
* for every string $`s`, the printer's spelling of the symbol $`s` lexes
  to $`\mathsf{sym}~s`;
* for every $`r < 2^{32}`, the printer's spelling of the location
  reference $`r` lexes to $`\mathsf{locref}~r`;
* for every natural number $`n`, its decimal digits lex to
  $`\mathsf{int}~n`: a line or a column of a location;
* for every string $`s`, $`s` quoted lexes to $`\mathsf{str}~s`.

These read a printed text piece by piece from its first character.
:::

:::readable Koan.Text.boundary_space (fingerprint := "5555335589865393236")
*Lemma: a space is at the end of a token.* For all characters $`c`, a space
then $`c` is at the end of a token.
:::

:::readable Koan.Text.SpellsEach Koan.Text.SpellsEach.map Koan.Text.SpellsEach.append (pin := Koan.Text.Spells) (fingerprint := "10938635310346825001")
*Definition and theorems: each string of a list spells its tokens.* A list
of strings $`s_1, \dots, s_n` spells the lists of tokens
$`t_1, \dots, t_m` _one by one_ when $`n = m` and
$`\mathrm{spells}(s_i, t_i)` for each $`i`.

* For every list $`x_1, \dots, x_n` and functions $`f` to strings and
  $`g` to tokens, if $`\mathrm{spells}(f(x), g(x))` for each $`x` of the
  list, then $`f(x_1), \dots, f(x_n)` spell
  $`g(x_1), \dots, g(x_n)` one by one.
* Two lists that spell one by one, one after the other, spell one by one.
:::

:::readable Koan.Text.spells_commaSep Koan.Text.spells_spaceSep (fingerprint := "8182403092027166950")
*Theorems: a list written with separators spells its tokens.* For every
list of strings $`s_1, \dots, s_n` that spells the lists of tokens
$`t_1, \dots, t_n` one by one:

* the strings written with `, ` between them spell
  $`t_1~\texttt{,}~t_2~\dots~\texttt{,}~t_n`;
* the strings written with a space between them spell
  $`t_1~t_2~\dots~t_n`.

The printer writes arguments, operands, results and attributes this way.
:::

:::readable Koan.Text.forall_mem_intercalate (fingerprint := "17053709805221999473")
*Lemma: what holds of a joined list holds of its parts.* For every test
$`P` on tokens, separator $`x` and lists of tokens $`t_1, \dots, t_n`: if
every token of $`t_1~x~t_2~\dots~x~t_n` passes $`P`, so does every token
of each $`t_i`. It hands the condition that tokens can be written down to
the elements of a list.
:::
