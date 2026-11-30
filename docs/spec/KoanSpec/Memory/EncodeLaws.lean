import VersoManual
import Koan.Memory.EncodeLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the laws of values in units, which
renders `Koan.Memory.EncodeLaws` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Laws of values in units: readable blocks" =>

:::moduleDocs (fingerprint := "1748372314739531294")
:::

:::readable Koan.ByteOrder.place_place Koan.ByteOrder.length_place Koan.ByteOrder.mem_place Koan.ByteOrder.place_replicate (fingerprint := "4968633252517460190")
*Theorem: placing in a byte order.* $`\mathrm{place}_o(\mathrm{place}_o(\vec{x})) = \vec{x}`.
Placing keeps the number of units and which units there are, and units
that are all the same stay as they are.
:::

:::readable Koan.Memory.le_mul_unitsFor Koan.Memory.unitsFor_pos (fingerprint := "13090067903701504986")
*Theorem: enough units.* If $`u > 0`, then $`w \le u \cdot \lceil w/u \rceil`:
the units hold every bit of the value. If also $`w > 0`, there is at
least one unit.
:::

:::readable Koan.Memory.length_digits Koan.Memory.length_encodeInt Koan.Memory.length_fragments Koan.Memory.length_encodePtr (fingerprint := "16481935148375834692")
*Theorem: an encoding takes the type's size.* An integer of $`w` bits,
poison included, takes $`\lceil w/u \rceil` units, and a pointer type that
takes $`k` units takes $`k`, for a pointer or poison, at every byte order.
:::

:::readable Koan.Memory.unitsValue_digits (fingerprint := "15267497697147086120")
*Theorem: digits stand for the number, cut.* $`\mathrm{digits}_k(n)`
stands for $`n \bmod 2^{u \cdot k}`.
:::

:::readable Koan.Memory.unitsValue_encodeInt (fingerprint := "5944706086165828907")
*Theorem: zero padding.* If $`u > 0`, the units of $`\mathrm{enc}_o(b)`,
placed back, stand for $`b` itself: every bit past $`b`'s width is zero.
:::

:::readable Koan.Memory.unitsValue_eq_none (fingerprint := "6785705871616459779")
*Theorem: units that are not all bits stand for no number.* If one of
$`\vec{x}` is poison or a pointer's fragment, $`\vec{x}` stands for no
number.
:::

:::readable Koan.Memory.decodeInt_eq_value Koan.Memory.decodeInt_ignores_padding (fingerprint := "2077351935206969224")
*Theorem: decoding ignores the padding.* $`\lceil w/u \rceil` units whose
placed units stand for $`n` decode to $`n \bmod 2^w`. So two such lists
whose numbers agree on their low $`w` bits decode to the same value,
whatever bits past $`w` they hold.
:::

:::readable Koan.Memory.decodeInt_encodeInt_value Koan.Memory.decodeInt_encodeInt_poison Koan.Memory.decodeInt_encodeInt (fingerprint := "9208961286532649659")
*Theorem: the integer law.* If $`u > 0` and $`w > 0`, then for every
byte order $`o` and every value $`v` of $`\mathsf{i}N`, $`N = w`, poison
included,

$$`\mathrm{dec}_o(\mathrm{enc}_o(v)) = v`
:::

:::readable Koan.Memory.decodePtr_encodePtr (fingerprint := "4187496360131415204")
*Theorem: the pointer law.* If a pointer takes $`k > 0` units, then for
every byte order $`o` and every value $`v` of the pointer type, poison
included, $`\mathrm{dec}_o(\mathrm{enc}_o(v)) = v`. The decoded pointer
keeps its provenance.
:::

:::readable Koan.Memory.decodePtr_encodePtr_ne (fingerprint := "10771897624889835859")
*Theorem: a pointer stays in its memory.* If $`m \ne m'`, decoding as a
pointer of $`m'` the encoding of a value of the pointer type of $`m`
gives $`\mathsf{poison}`, at any byte orders and sizes: a pointer moves
between memories only through an op (ADR-2026-11-09-1542).
:::

:::readable Koan.Memory.mem_digits Koan.Memory.exists_mem_encodePtr (fingerprint := "3273069317951275954")
*Theorem: what the units are.* Every unit of an integer's digits is bits.
A pointer type that takes $`k > 0` units has, in each encoding, a unit
that is not bits: a fragment, or poison.
:::

:::readable Koan.Memory.decodeInt_encodePtr Koan.Memory.decodePtr_encodeInt (fingerprint := "14149777024043988857")
*Theorem: punned decodings give poison.* At any byte orders $`o` and
$`o'`, decoding as an integer the encoding of a pointer type that takes
$`k > 0` units gives $`\mathsf{poison}`, and so does decoding as a
pointer an integer's encoding.
:::

:::readable Koan.Memory.load_store_encodeInt Koan.Memory.load_store_encodePtr (fingerprint := "14197770616469615798")
*Theorem: through memory.* If storing $`\mathrm{enc}_o(v)` through $`p`
gives $`M'`, then loading from $`M'` the units of $`v`'s type through
$`p`, and decoding them, gives $`v` back, poison included: for an integer
of $`w > 0` bits in units of $`u > 0` bits, and for a pointer type that
takes $`k > 0` units, whose pointer keeps its provenance.
:::

:::readable Koan.Memory.eq_of_isRefinedBy_noPoison Koan.Memory.replicate_poison_isRefinedBy (pin := Koan.Memory.MemUnit.IsRefinedBy) (fingerprint := "13488514835770281402")
*Theorems: units that refine others.* A unit of bits or a fragment is
{ref "The-koan-specification--Memory--Refining-memories"}[refined] only by
itself, so units of which none is poison are refined only by themselves.
Poison units are refined by any units, as many.
:::

:::readable Koan.Memory.encodeInt_isRefinedBy Koan.Memory.decodeInt_isRefinedBy (fingerprint := "5730315745297941952")
*Theorems: integers in units keep refinement.* At every byte order $`o`,
if $`v \sqsubseteq v'`, then $`\mathrm{enc}_o(v) \sqsubseteq \mathrm{enc}_o(v')`:
poison's units, all poison, are refined by any units, and a value refines
only itself. If $`\vec{x} \sqsubseteq \vec{x}'`, then the integers they
decode to refine each other: units that decode to a value are all bits,
and so are refined only by themselves.
:::

:::readable Koan.Memory.encodePtr_isRefinedBy Koan.Memory.decodePtr_isRefinedBy (fingerprint := "5900960076224939612")
*Theorems: pointers in units keep refinement.* In the same way, the
encodings of pointers that refine others refine the others' encodings, and
units that refine others decode, as pointers, to values that refine the
others': units that decode to a pointer are its fragments, refined only by
themselves.
:::
