import VersoManual
import Koan.Prelude
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on equality of names and numbers, which
renders `Koan.Prelude`. Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Equality of names and numbers: readable blocks" =>

:::moduleDocs (fingerprint := "1514427885821873725")
:::

:::readable Koan.instBEqString (fingerprint := "420965800421861921")
*Definition: equality of strings.* Two strings are equal, by $`==`, when
they are the same string. Koan decides this by the decidable equality of
strings, so the kernel can compute it.
:::

:::readable Koan.instLawfulBEqString Koan.instLawfulBEqNat (fingerprint := "17018791316493195500")
*Theorem: equality of strings and of numbers is lawful.* For strings and
for natural numbers, $`a == b` holds exactly when $`a = b`. Both facts come
from decidable equality, with no axiom of choice.
:::

:::readable Koan.instBEqBitVec Koan.instLawfulBEqBitVec (fingerprint := "10063588096714527540")
*Definition and theorem: equality of bit vectors.* Two bit vectors of the
same width are equal, by $`==`, when they have the same bits, and
$`a == b` holds exactly when $`a = b`. Koan decides this by the decidable
equality of bit vectors, so the kernel can compute it, with no axiom of
choice.
:::
