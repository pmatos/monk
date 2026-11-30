import VersoManual
import Koan.Text.LexAccepted
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on what the lexer accepts, which renders
`Koan.Text.LexAccepted` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "What the lexer accepts: readable blocks" =>

:::moduleDocs (fingerprint := "3996720461219425290")
:::

:::readable Koan.Text.bind_eq_ok (fingerprint := "17647912058474426905")
*Lemma: proof plumbing.* A chain of two steps, each of which ends with a
result or an error, ends with a result $`b` only when the first step ends
with some result $`a` and the second step, run on $`a`, ends with $`b`.
The proofs below take the parser's readers apart one step at a time with
it.
:::

:::readable Koan.Text.mem_takeWhile Koan.Text.isName_takeWhile Koan.Text.isWord_takeWhile (pin := Koan.isName) (pin := Koan.isWord) (pin := Koan.isWordStart) (fingerprint := "9676722384800191896")
*Lemmas: a leading run of name characters is a name, or a word.* For
every test $`p` on characters and every list of characters, each
character of the longest prefix of the list whose characters all pass
$`p` passes $`p`. So, for
every list of characters:

* when the longest run of
  {ref "The-koan-specification--Abstract-syntax--Modules___-functions___-blocks-and-ops"}[name characters]
  at its start is not empty, that run is a name;
* for every character that may start a word, that character followed by
  the longest run of name characters at the start of the list is a word.

A name is one or more name characters, and a word is a name whose first
character is a letter or `_`. The lexer reads a value, a label and a word
in exactly this way, so these lemmas are what make its tokens names and
words.
:::

:::readable Koan.Text.map_eq_ok Koan.Text.lexFraction_writable Koan.Text.lexHex_writable Koan.Text.lexFloat_writable Koan.Text.lexNumber_writable (pin := Koan.Text.lexFraction) (pin := Koan.Text.lexHex) (pin := Koan.Text.lexFloat) (pin := Koan.Text.lexNumber) (pin := Koan.FloatLit.valid) (fingerprint := "1332909928005238943")
*Theorems: every float literal and number that the lexer reads can be
written.* A step that ends with a result and then has a map applied ends
with a result only when the step did, and the map of its result is that
result: the proofs take the readers of float literals apart with it. A
decimal float literal that the lexer reads after `.` and a digit has that
digit and every digit after it as its fraction, so its fraction is one or
more digits; hexadecimal bits that it reads after `0x` are every lowercase
hexadecimal digit after it, and it rejects them when there is none. So
every float literal that it reads can be written, and so can every number
it reads from a first digit, an integer or a float literal.
:::

:::readable Koan.Text.lexInt_writable Koan.Text.lexAt_writable Koan.Text.lexToken_writable (pin := Koan.Text.lexInt) (pin := Koan.Text.lexAt) (pin := Koan.Text.lexToken) (pin := Koan.Text.Tok.Writable) (pin := Koan.Location.limit) (pin := Koan.isWordStart) (fingerprint := "14257485050858084218")
*Theorems: every token that the lexer reads can be written.* For every
character $`c`, the characters after it, and position in the text, from
which the reader counts where the next token starts and which its error
messages cite: every token that the reader of one
{ref "The-koan-specification--Text-format--The-parser"}[token] reads from
$`c` on
{ref "The-koan-specification--Text-format--Lexing-printed-text"}[can be written].
So can every integer that it reads after a first digit, with or without a
`-` before it, and every token that it reads after `@`. Case by case:

* a value or a label is `%` or `^` and the longest run of name characters
  after it, and the reader rejects it when that run is empty, so its name
  is a name;
* a word starts with a letter or `_` and takes in every name character
  after it, so it is a word;
* after `@`, a number of $`2^{32}` or more is an error at the number, so a
  location reference $`\mathsf{locref}~r` has $`r < 2^{32}`;
* a float literal can be written, by the theorems above;
* a symbol, an integer, a string and a punctuation token can always be
  written.

The reader gives no other token: whitespace and comments give no token at
all, and the end of the text, $`\mathsf{eof}`, is added by the loop that
calls it.
:::

:::readable Koan.Text.TokensWritable (pin := Koan.Text.lexFrom) (fingerprint := "15519706432031318198")
*Definition: a list of tokens that can be written.* A list of tokens
$`\mathit{ts}` _can be written_, written $`\mathrm{writable}(\mathit{ts})`,
when each of its tokens is $`\mathsf{eof}` or can be written. The lexer
ends every list it gives with $`\mathsf{eof}`, which has no spelling, and
the readers of the grammar read it only to check that the text has ended;
so it is allowed here, and every other token must be one that the printer
could write.
:::

:::readable Koan.Text.lexFrom_writable Koan.Text.lex_writable (pin := Koan.Text.lexFrom) (pin := Koan.Text.lex) (fingerprint := "9156953620743810243")
*Theorems: the lexer's step.* The lexer's loop reads a text from a
position, keeping the tokens it has read so far. For every list of
characters, position, and list of tokens read so far each of which can be
written: if the loop ends with the tokens $`\mathit{ts}`, then
$`\mathrm{writable}(\mathit{ts})`. Each step of the loop drops a space, a
tab, a line feed or a comment, or adds the token that the reader of one
token reads, which can be written; at the end of the characters it adds
$`\mathsf{eof}`.

So, for every text $`t`, when the
{ref "The-koan-specification--Text-format--The-parser"}[lexer] reads $`t`
as the tokens $`\mathit{ts}`, from line 1, column 1, with no token read
before:

$$`\mathrm{lex}(t) = \mathsf{ok}(\mathit{ts}) \implies \mathrm{writable}(\mathit{ts})`

Here $`\mathrm{lex}(t) = \mathsf{ok}(\mathit{ts})` says that the lexer
reads $`t` without an error, and gives $`\mathit{ts}`. This is the first
of the parser's three steps: the grammar step starts from tokens that can
be written.
:::
