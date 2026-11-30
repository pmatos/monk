import VersoManual
import Koan.Memory.Laws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on memory laws, which renders
`Koan.Memory.Laws` (ADR-2026-11-05-2012). Each block explains declarations of
that module and pins their fingerprint; the build fails when the Lean
changes under it.
-/

#doc (Manual) "Memory laws: readable blocks" =>

:::moduleDocs (fingerprint := "11880215585543119181")
:::

:::readable Koan.Memory.Block.write_length (fingerprint := "2629073226993320874")
*Theorem: a write keeps a block's size.* If $`o + |\vec{y}| \le |\vec{x}|`,
then writing $`\vec{y}` at $`o` leaves the block with $`|\vec{x}|` units.
:::

:::readable Koan.Memory.Block.read_write_same (fingerprint := "16310692649476885294")
*Theorem: a read gives back what a write wrote.* If
$`o + |\vec{y}| \le |\vec{x}|`, then reading $`|\vec{y}|` units at $`o`
after writing $`\vec{y}` there gives $`\vec{y}`.
:::

:::readable Koan.Memory.Block.read_write_disjoint (fingerprint := "12837259937907513603")
*Theorem: a write leaves the units it does not touch.* If
$`o + |\vec{y}| \le |\vec{x}|`, and the $`n` units from $`o'` lie wholly
before or wholly after the units from $`o` to $`o + |\vec{y}|`, then
reading them after writing $`\vec{y}` at $`o` gives what it gave before.
:::

:::readable Koan.Memory.Memory.locate_eq_ok (fingerprint := "4917058201810017840")
*Theorem: when an access succeeds.* An access of $`n` units through
$`(a^?, o)` lands in the block $`b` of the allocation $`a`, at offset $`o`,
exactly when the pointer has provenance for $`a`, $`M[a] = b`, $`b` is
live, $`0 \le o` and $`o + n \le |b|`.
:::

:::readable Koan.Memory.Memory.locate_none Koan.Memory.Memory.locate_unknown (fingerprint := "16045615415075695384")
*Theorem: an access without provenance is UB.* An access through a pointer
with no provenance faults with $`\mathsf{noProvenance}`, and so does one
through a pointer whose allocation the memory does not have.
:::

:::readable Koan.Memory.Memory.locate_freed (fingerprint := "18155222431222351749")
*Theorem: an access to a freed allocation is UB.* If $`M[a]` is not live,
every access through a pointer with provenance for $`a` faults with
$`\mathsf{freed}`.
:::

:::readable Koan.Memory.Memory.locate_outOfBounds (fingerprint := "9950483245102593221")
*Theorem: an access out of bounds is UB.* If $`M[a]` is live and the
$`n` units from $`o` are not all inside it, the access of $`n` units
through $`(a, o)` faults with $`\mathsf{outOfBounds}`.
:::

:::readable Koan.Memory.Memory.load_eq_error Koan.Memory.Memory.store_eq_error Koan.Memory.Memory.store_of_locate_error (fingerprint := "678928458033614292")
*Theorem: loads and stores fault as their accesses do.* A load of $`n`
units faults exactly when its access of $`n` units does, for the same
reason. A store of $`\vec{y}` faults exactly when its access of
$`|\vec{y}|` units does, for the same reason, or when that access lands in
a constant block, with $`\mathsf{constant}`. So a store whose access
faults faults for the same reason.
:::

:::readable Koan.Memory.Memory.load_of_locate Koan.Memory.Memory.store_of_locate Koan.Memory.Memory.store_constant Koan.Memory.Memory.store_ok_const (fingerprint := "9882107126460827659")
*Theorem: what a successful access does.* When an access lands in the
block $`b` of $`a` at offset $`o`, a load gives $`b`'s units from $`o` on,
and a store of $`\vec{y}` gives $`M` with $`M[a] := b[o := \vec{y}]` when
$`b` is not constant, and faults with $`\mathsf{constant}` when it is,
wherever in $`b` it lands. So a store that succeeds landed in a block that
is not constant.
:::

:::readable Koan.Memory.Memory.store_eq_ok (fingerprint := "18072247345730954484")
*Theorem: what a store leaves.* If storing $`\vec{y}` through $`p` gives
$`M'`, then its access landed in some block $`b` of $`a` at $`o`, and
$`M'` is $`M` with $`M[a] := b[o := \vec{y}]`.
:::

:::readable Koan.Memory.Memory.alloc_fst (fingerprint := "1518941151244541400")
*Theorem: the pointer an allocation gives.* Allocating in $`M` gives the
pointer $`(|M|, 0)`: provenance for the new allocation, which no allocation
had before, and its first unit.
:::

:::readable Koan.Memory.Memory.alloc_blocks_lt Koan.Memory.Memory.alloc_blocks_new (fingerprint := "11976836230348950176")
*Theorem: an allocation adds one block and changes none.* After an
allocation of $`n` units of kind $`k`, aligned to $`\alpha`, every
allocation $`a < |M|` has the block it had, and the new allocation $`|M|`
has the live block $`(k, \alpha, \mathsf{poison}^n, \mathsf{true}, \bot, \mathsf{false})`,
with no address, not constant.
:::

:::readable Koan.Memory.Memory.locate_alloc (fingerprint := "15537369500933727773")
*Theorem: an allocation changes no other access.* After allocating in
$`M`, every access through a pointer without provenance for the new
allocation $`|M|` lands where it landed before, in the same block, or
faults for the same reason.
:::

:::readable Koan.Memory.Memory.load_alloc (fingerprint := "11954657165124989625")
*Theorem: fresh memory holds poison.* After allocating $`s` units, a load
of $`n` units through $`(|M|, o)`, with $`0 \le o` and $`o + n \le s`,
gives $`\mathsf{poison}^n`.
:::

:::readable Koan.Memory.Memory.store_blocks_ne (fingerprint := "18247958538511054740")
*Theorem: a store changes no other allocation.* If storing through $`p`
gives $`M'`, then $`M'[a] = M[a]` for every allocation $`a` that $`p` has
no provenance for.
:::

:::readable Koan.Memory.Memory.store_shape (fingerprint := "4659636948109180593")
*Theorem: a store keeps every allocation's shape.* If a store gives
$`M'`, then for every $`a`, $`M'[a]` has the kind, alignment, size,
liveness and constness of $`M[a]`, and $`M'` has a block for $`a` exactly when $`M` has
one.
:::

:::readable Koan.Memory.Memory.locate_store (fingerprint := "4533638832516170720")
*Theorem: a store changes no access's outcome.* If a store gives $`M'`,
then every access in $`M'` lands in the allocation and at the offset where
it landed in $`M`, or faults for the same reason.
:::

:::readable Koan.Memory.Memory.load_store_same (fingerprint := "13419091978402444261")
*Theorem: a load after a store gives what was stored.* If storing
$`\vec{y}` through $`p` gives $`M'`, then loading $`|\vec{y}|` units through
$`p` in $`M'` gives $`\vec{y}`.
:::

:::readable Koan.Memory.Memory.load_store_ne (fingerprint := "9157910577890108998")
*Theorem: a store leaves loads from other allocations.* If storing through
$`p` gives $`M'`, then every load in $`M'` through a pointer whose
provenance differs from $`p`'s gives what it gave in $`M`.
:::

:::readable Koan.Memory.Memory.load_store_disjoint (fingerprint := "15555826662249661165")
*Theorem: a store leaves loads of units it does not touch.* If storing
$`\vec{y}` through $`p = (a, o)` gives $`M'`, then a load of $`n` units
through $`(a, o')`, where $`o' + n \le o` or $`o + |\vec{y}| \le o'`, gives
in $`M'` what it gave in $`M`.
:::

:::readable Koan.Memory.Memory.free_blocks_ne (fingerprint := "15965977608634036085")
*Theorem: a free changes no other allocation.* After freeing $`a`, every
allocation $`a' \ne a` has the block it had.
:::

:::readable Koan.Memory.Memory.locate_free (fingerprint := "6694003963045529988")
*Theorem: after a free, every access is UB.* If $`a < |M|`, then after
freeing $`a`, every access through a pointer with provenance for $`a`
faults with $`\mathsf{freed}`.
:::
