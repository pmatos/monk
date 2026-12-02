import VersoManual
import Koan.Memory.CanonicalLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on canonical layout laws, which renders
`Koan.Memory.CanonicalLaws` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Canonical layout laws: readable blocks" =>

:::moduleDocs (fingerprint := "956016772044766170")
:::

:::readable Koan.Memory.le_bumpFrom Koan.Memory.dvd_bumpFrom (pin := Koan.Memory.bumpFrom) (fingerprint := "7307088923085225765")
*Theorems: where a canonical address is.* A layout from $`c` puts every
block at $`c` or above, and a block of alignment $`\alpha > 0` at a
multiple of $`\alpha`.
:::

:::readable Koan.Memory.bumpFrom_lt Koan.Memory.Memory.bump_lt (pin := Koan.Memory.Memory.bump) (fingerprint := "880017135252645232")
*Theorems: canonical addresses do not overlap.* For $`i < j` and a block
$`M[i]` of size $`n`, $`\mathrm{bump}_M(i) + n < \mathrm{bump}_M(j)`: the
earlier block ends, with the address after it, before the later starts.
:::

:::readable Koan.Memory.bumpFrom_append Koan.Memory.Memory.bump_alloc (fingerprint := "3143641113917398977")
*Theorems: allocating moves no canonical address.* Adding a block after
the others keeps the canonical address of each of them, so
$`\mathrm{bump}_{M'}(a) = \mathrm{bump}_M(a)` for every $`a < |M|`, where
$`M'` is $`M` after an allocation.
:::

:::readable Koan.Memory.Memory.fits_bump Koan.Memory.Memory.canonical_bump (pin := Koan.Memory.Memory.canonical) (fingerprint := "10430656147258955782")
*Theorems: the canonical address fits.* Let $`M[a]` have alignment
$`\alpha > 0` and size $`n`, and let every allocation $`j` of $`M` with
an address have $`\mathrm{bump}_M(j)` as its address. If
$`\mathrm{bump}_M(a) + n \le hi`, then $`\mathrm{bump}_M(a)` fits $`a`:
blocks made before $`a` end before it, and blocks made after start after
it. The canonical layout then gives $`\mathrm{bump}_M(a)`.
:::

:::readable Koan.Memory.reuseWitness Koan.Memory.reuseWitness_reuses Koan.Memory.addresses_not_fresh (fingerprint := "13240598236241313601")
*Theorems: addresses are not fresh.* In the memory of the witness, an
allocation of 4 bytes aligned to 4 is given the address 4 and freed, then
a second one like it is made. The first has the address 4 and is freed,
the address 4 fits the second with 64-bit pointers under the strictest
reading of the bounds, and exposing the
second at 4 gives it the address 4. So the spec does not imply that a
freed allocation's address is never given to a later allocation:

$$`\lnot\, \forall M, lo, hi, a < a', z.\ \mathrm{addr}_M(a) = z \land M[a]\ \text{freed} \implies \lnot\, \mathrm{fits}_M(a', z)`

No law may assume fresh addresses, since native stack slots are reused
(the human's ruling of 2026-11-10 on pmatos/funk#232).
:::
