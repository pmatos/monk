import VersoManual
import Koan.Memory.Policy
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on address policies, which renders
`Koan.Memory.Policy` (ADR-2026-11-05-2012). Each block explains declarations
of that module and pins their fingerprint; the build fails when the Lean
changes under it.
-/

#doc (Manual) "Address policies: readable blocks" =>

:::moduleDocs (fingerprint := "13029937157943458891")
:::

:::readable Koan.Memory.Place Koan.Memory.Memory.places (pin := Koan.Memory.Block.shape) (fingerprint := "9167465155325069465")
*Definition: what a policy sees.* The place of a block is its shape, its
kind, alignment, size, liveness and constness, with its address $`y^?`. The places of
a memory $`M` are the places of its blocks, in the order the allocations
were made. They hold no unit, so memories that refine each other have the
same places.
:::

:::readable Koan.Memory.Policy Koan.Memory.Policy.canonical (fingerprint := "11897425218463568949")
*Definition: an address policy.* An address policy $`g` for a memory maps
the places of its blocks and an allocation $`a` to the address it
proposes for $`a`, or to none. The canonical policy proposes none.
:::

:::readable Koan.Memory.Memory.admits Koan.Memory.Memory.fallback Koan.Memory.Memory.choose (pin := Koan.Memory.Memory.fits) (pin := Koan.Memory.Memory.canonical) (pin := Koan.Memory.alignUp) (fingerprint := "604907862278800616")
*Definitions: the addresses that may be given, and the one given.* Between
the bounds $`lo` and $`hi`, the address $`z` may be given to the
allocation $`a` of $`M`, with $`M[a] = b = (k, \alpha, \vec{x}, \ell, y^?)`,
when $`z` fits $`a`, or when $`a` is freed and

$$`lo \le z \;\land\; \alpha \mid z \;\land\; z + \mathrm{ext}(b) \le hi`

No access reaches a freed allocation, and a live one may take its
addresses, so a freed one takes room from none: a dangling pointer may be
given the address of a live allocation, as a native stack slot is reused.
The human ruled this on 2026-11-20 (pmatos/funk#232).

The fallback is the canonical address, or, when there is none, the first
multiple $`\lceil lo \rceil_\alpha` of $`\alpha` from $`lo`, when it may be
given. The address given on the proposal $`y^?` is

$$`\mathrm{choose}_M(a, y^?) = \begin{cases} y & \text{if } y^? = y \text{ and } y \text{ may be given to } a \\ \mathrm{fallback}_M(a) & \text{otherwise} \end{cases}`

which is none when no address may be given.
:::

:::readable Koan.Memory.addrHi Koan.Memory.noAddressReason (fingerprint := "17041647454500680883")
*Definitions: the bounds of a run, and the UB of exhaustion.* A memory of
$`P`-bit pointers gives addresses between $`lo = 1` and $`hi = 2^P - 1`
(the human's ruling of 2026-11-18 on pmatos/funk#232, Q4). When no address may be
given, the run's UB gives the reason "an exposure that no address fits"
(Q5).
:::

:::readable Koan.Memory.Memories.expose (pin := Koan.Memory.Memory.addrOf) (pin := Koan.Memory.Memory.expose) (fingerprint := "4748572917876755214")
*Definition: exposing a pointer.* Exposing the pointer $`p = (a^?, o)` of
the memory $`x` of $`S`, of $`P`-bit pointers, under the policy $`g`,
gives an integer of $`P` bits and the memories after:

* with no provenance, $`(o \bmod 2^P, S)`;
* when $`a` has the address $`y`, $`((y + o) \bmod 2^P, S)`;
* when $`a` has none, and
  $`\mathrm{choose}_{S(x)}(a, g(\mathrm{places}(S(x)), a)) = y` between
  $`1` and $`2^P - 1`, $`((y + o) \bmod 2^P, S')`, where $`S'` is $`S`
  with $`a` exposed at $`y` in $`x`;
* when $`x` has no allocation $`a`, which no run makes, $`(o \bmod 2^P, S)`;
* none otherwise: no address may be given.

The remainder is taken on integers, so a negative sum wraps from the top.
:::
