import VersoManual
import Koan.Text.LexFloats
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on reading printed float literals, which
renders `Koan.Text.LexFloats` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Reading printed float literals: readable blocks" =>

:::moduleDocs (fingerprint := "16114666258751302281")
:::

:::readable Koan.Text.expChars (pin := Koan.Text.printInt) (fingerprint := "7143794767505044738")
*Definition: the characters of an exponent.* The exponent part of a
decimal float literal is `e` followed by the printed integer $`x`, when the
literal has the exponent $`x`, and nothing when it has none.
:::

:::readable Koan.Text.lexEnd_boundary Koan.Text.ne_of_boundary (pin := Koan.Text.lexEnd) (pin := Koan.Text.Boundary) (pin := Koan.Text.isHexDigit) (fingerprint := "13642509778121917977")
*Theorem: a literal may end at the end of a token.* When characters $`c`
are {ref "The-koan-specification--Text-format--Maximal-munch"}[at the end of a token],
the lexer's check that a number ends before $`c` passes.

*Theorem: what a token's end is not.* The first character of characters at
the end of a token is not `e`, `x`, `.`, a lowercase hexadecimal digit or
a decimal digit: each of those is a name character.
:::

:::readable Koan.Text.lexExponent_spells Koan.Text.notDigit_expChars (pin := Koan.Text.lexExponent) (pin := Koan.Text.expChars) (fingerprint := "11550245063375030011")
*Theorem: an exponent reads back.* For every exponent $`x`, or none, and
characters $`c` at the end of a token, the lexer reads the exponent part of
$`x` followed by $`c` as $`x`, and leaves $`c`. A negative exponent is
never $`-0` and its digits have no leading zero, as the printer writes it.

*Theorem: no digit follows a fraction.* The exponent part followed by
characters at the end of a token does not start with a decimal digit, so
the fraction before it ends where it starts.
:::

:::readable Koan.Text.takeWhile_digits' Koan.Text.lexFraction_spells (pin := Koan.Text.lexFraction) (pin := Koan.FloatLit.print) (fingerprint := "12059596736035942988")
*Theorem: digits are taken up to the first non-digit.* When the characters
$`\mathit{ds}` are all decimal digits and characters $`c` do not start
with one, the digits at the start of $`\mathit{ds}~c` are $`\mathit{ds}`,
and what follows them is $`c`.

*Theorem: a fraction reads back.* For a fraction of one or more decimal
digits $`f~\mathit{fs}`, an exponent $`x` or none, and characters $`c` at
the end of a token, the lexer reads $`f~\mathit{fs}`, the exponent part of
$`x` and $`c`, after the `.` of a literal with sign $`s` and whole part
$`w`, as the decimal literal with sign $`s`, whole part $`w`, fraction
$`f~\mathit{fs}` and exponent $`x`, and leaves $`c`.
:::

:::readable Koan.Text.whole_toDigits Koan.Text.lexFloat_dec (pin := Koan.Text.afterWhole) (pin := Koan.Text.wholeValue) (pin := Koan.Text.lexFloat) (fingerprint := "1481543521916552677")
*Theorem: the whole part of a printed number.* When the decimal digits of
the number $`n` are $`d~\mathit{ds}` and characters $`c` do not start with
a digit, the whole part of $`d~\mathit{ds}~c` is all of $`d~\mathit{ds}`:
$`c` follows it, and its value is $`n`. A whole part `0` is one digit,
since printed numbers have no leading zeros.

*Theorem: a decimal float literal reads back from its first digit.* With
the whole part $`n` printed as $`d~\mathit{ds}`, the lexer's reader of
float literals reads $`d~\mathit{ds}`, `.`, a fraction of one or more
digits, the exponent part of $`x` and characters $`c` at the end of a
token as the decimal literal of those parts, and leaves $`c`.
:::

:::readable Koan.Text.lexHex_spells Koan.Text.lexFloat_hex (pin := Koan.Text.lexHex) (pin := Koan.Text.lexFloat) (fingerprint := "2713450720631597076")
*Theorem: hexadecimal bits read back.* For one or more lowercase
hexadecimal digits $`\mathit{ds}` and characters $`c` at the end of a
token, the lexer reads $`\mathit{ds}~c` after `0x` as the literal of the
bits $`\mathit{ds}`, and leaves $`c`; and its reader of float literals
reads `0`, `x`, $`\mathit{ds}` and $`c` the same way.
:::

:::readable Koan.Text.readsToken_dec Koan.Text.readsToken_negDec Koan.Text.readsToken_hex (pin := Koan.Text.ReadsToken) (pin := Koan.Text.lexToken) (pin := Koan.Text.lexNumber) (fingerprint := "5307145401805596729")
*Theorems: each printed float literal is one token.* Followed by
characters $`c` at the end of a token, the lexer reads as one token, and
leaves $`c`:

* a decimal float literal with no `-`, from its first digit;
* a decimal float literal with `-`, from the `-`;
* hexadecimal bits, from the `0` of `0x`.

These are the cases of float literals in the proof that every printed token
reads back as itself.
:::
