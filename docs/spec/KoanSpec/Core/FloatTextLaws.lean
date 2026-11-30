import VersoManual
import Koan.Core.FloatTextLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on float constants read back, which
renders `Koan.Core.FloatTextLaws` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Float constants read back: readable blocks" =>

:::moduleDocs (fingerprint := "4194127132603594777")
:::

:::readable Koan.Core.hexValue_replicate_zero Koan.Core.readFloatLit_hexLit (pin := Koan.Text.hexValue) (pin := Koan.Core.hexLit) (pin := Koan.Core.readFloatLit) (fingerprint := "3965923176055294766")
*Theorem: leading zeros add nothing to hexadecimal digits.* The value of
$`k` zeros followed by the digits $`\mathit{ds}` is the value of
$`\mathit{ds}`.

*Theorem: hexadecimal bits read back.* For all bits $`b` of
$`\mathsf{float}\langle e,m \rangle`,
$`\mathrm{readlit}_{e,m}(\mathrm{hexlit}(b)) = b`. The digits of $`b` are
at most $`\lceil (1+e+m)/4 \rceil`, since $`b < 2^{1+e+m} \le
16^{\lceil (1+e+m)/4 \rceil}`, so the padding makes exactly that many, and
their value is $`b`.
:::

:::readable Koan.Core.mem_padDigits Koan.Core.padDigits_ne_nil Koan.Core.isDigit_of_padDigits (pin := Koan.Core.padDigits) (fingerprint := "862737017044021534")
*Theorems: padded digits.* Each character of $`\mathrm{pad}_k(\mathit{ds})`
is `0` or a character of $`\mathit{ds}`; padding digits that are not empty
gives digits that are not empty; and each character of the padded decimal
digits of a number is a decimal digit.
:::

:::readable Koan.Core.decimalLayout_valid Koan.Core.hexLit_valid Koan.Core.decimalLit_valid Koan.Core.floatLit_valid (pin := Koan.FloatLit.valid) (pin := Koan.Core.decimalLayout) (pin := Koan.Core.decimalLit) (pin := Koan.Core.floatLit) (fingerprint := "8789552908299596413")
*Theorems: every spelling can be written.* A decimal that
$`\mathrm{layout}` gives, hexadecimal bits, a decimal that
$`\mathrm{declit}` gives, and so the spelling $`\mathrm{floatlit}(b)` of
every float, are
{ref "The-koan-specification--Abstract-syntax--Modules___-functions___-blocks-and-ops"}[writable]
float literals: a decimal's fraction is one or more decimal digits, and
hexadecimal bits are one or more lowercase hexadecimal digits.
:::

:::readable Koan.Core.decodeFloatLit_floatLit Koan.Core.floatLit_of_decode (pin := Koan.Core.floatLit) (pin := Koan.Core.decodeFloatLit) (fingerprint := "10529882510792158973")
*Theorem: the spelling of a float reads back as it.* For all bits $`b` of
$`\mathsf{float}\langle e,m \rangle`,
$`\mathrm{decodelit}_{e,m}(\mathrm{floatlit}_{e,m}(b)) = b`. The spelling
is a decimal only when that decimal reads back as $`b`, and hexadecimal
bits always do.

*Theorem: a literal that decodes is the spelling of its bits.* If
$`\mathrm{decodelit}_{e,m}(l) = b`, then $`\mathrm{floatlit}_{e,m}(b) = l`,
since $`\mathrm{decodelit}` checks exactly that. These are the two laws
that the core dialect's text asks of a float constant.
:::
