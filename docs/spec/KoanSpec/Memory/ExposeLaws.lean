import VersoManual
import Koan.Memory.ExposeLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on exposure laws, which renders
`Koan.Memory.ExposeLaws` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Exposure laws: readable blocks" =>

:::moduleDocs (fingerprint := "2270364486601602293")
:::

:::readable Koan.Memory.Block.giveAddr_const Koan.Memory.Block.giveAddr_shape Koan.Memory.Block.giveAddr_units Koan.Memory.Block.giveAddr_live Koan.Memory.Block.giveAddr_write (pin := Koan.Memory.Block.giveAddr) (fingerprint := "6724306248544056342")
*Theorems: an address changes no block's contents.* Giving a block an
address keeps its constness, its shape, its units and its liveness, and
writing to it
then is giving the address to the block written.
:::

:::readable Koan.Memory.Memory.expose_getElem? Koan.Memory.Memory.expose_map Koan.Memory.Memory.expose_shapes Koan.Memory.Memory.expose_contents (pin := Koan.Memory.Memory.expose) (fingerprint := "1820588810125297242")
*Theorems: what exposing changes.* After exposing $`a` at $`z`, the
block $`a` is $`\mathrm{give}_z(M[a])` and every other block is as it
was. So exposing keeps whatever of each block giving it an address keeps:
every block keeps its shape and its units.
:::

:::readable Koan.Memory.Memory.addrOf_expose_of_none Koan.Memory.Memory.addrOf_expose_of_some Koan.Memory.Memory.addrOf_expose_ne (pin := Koan.Memory.Memory.addrOf) (fingerprint := "6645615623621562822")
*Theorems: the addresses after exposing.* Exposing an allocation of $`M`
with no address at $`z` gives it the address $`z`. One that has the
address $`y` keeps $`y`. Every other allocation keeps its address.
:::

:::readable Koan.Memory.Memory.locate_expose Koan.Memory.Memory.load_expose Koan.Memory.Memory.aligned_expose Koan.Memory.Memory.loadAligned_expose Koan.Memory.Memory.store_expose Koan.Memory.Memory.storeAligned_expose (fingerprint := "6749787370807476870")
*Theorems: exposing changes no access.* An access to an exposed memory
lands where it landed, in the block given the address, or faults for the
same reason. A load, aligned or not, gives what it gave, whether an
access is aligned is the same, and a store, aligned or not, faults for the
same reason or gives the memory it gave, exposed:

$$`\mathrm{store}(M[a := \mathrm{give}_z], p, \vec{y}) = \mathrm{store}(M, p, \vec{y})[a := \mathrm{give}_z]`
:::

:::readable Koan.Memory.Memory.addrOf_alloc_new Koan.Memory.Memory.addrOf_alloc_lt Koan.Memory.Memory.addrOf_free Koan.Memory.Memory.addrOf_store (fingerprint := "9286888340137657403")
*Theorems: the other operations keep addresses.* A new allocation has no
address. Allocating, freeing and storing keep the address of every
allocation, freed or live.
:::

:::readable Koan.Memory.Block.IsRefinedBy.giveAddr Koan.Memory.Memory.IsRefinedBy.expose (fingerprint := "16954838931234854589")
*Theorems: exposing keeps refinement.* Giving the same address to blocks
$`b \sqsubseteq b'` gives blocks that refine each other, since both have
the same address before. So exposing the same allocation at the same
address in $`M \sqsubseteq M'` gives memories that refine each other.
:::

:::readable Koan.Memory.Block.IsRefinedBy.extent Koan.Memory.Block.IsRefinedBy.leavesRoom Koan.Memory.roomFrom_isRefinedBy Koan.Memory.Memory.IsRefinedBy.addrOf Koan.Memory.Memory.IsRefinedBy.fits Koan.Memory.Memory.bumpFrom_isRefinedBy Koan.Memory.Memory.lowestFrom_isRefinedBy Koan.Memory.Memory.IsRefinedBy.lowestFit Koan.Memory.Memory.IsRefinedBy.canonical (fingerprint := "12783143038941993658")
*Theorems: refined memories agree on addresses.* Blocks that refine each
other have the same kind, liveness, size and address, so they take the
same {ref "The-koan-specification--Memory--Addresses"}[extent] and leave
room for the same addresses. In $`M \sqsubseteq M'` every allocation has the same
address, the same addresses fit it, its canonical address is the same,
the lowest address that fits it is the same, and the canonical layout
gives it the same address.
:::
